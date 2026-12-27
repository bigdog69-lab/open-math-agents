import Pentagon

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026
-- Source: N. Dolbilin, arXiv 2011.00558, Conjecture 1.
-- https://lefttosolve.com/chemistry/p/delone-set-crystalline-kernel-conjecture

/-!
# An icosahedron or a pair moved in both directions

Theorem CrystalSites.shell_or_pair strengthens the description of a
kernel-free ball. A near-minimizing pair can be chosen so that both
sites have local fivefold rotations and no higher order than six.
Either both sites move each other under some such rotations, or the
center is surrounded by the twelve vertices of a regular icosahedron
of radius the length of the pair, including the other site.

The key rigidity statement is CrystalSites.Best.axial_angle, followed
by the forced antipode in CrystalSites.Best.antipode. The argument
includes the case of a long initial chord. We do not assume that
local symmetries of one site are symmetries of the entire set.
The two remaining alternatives are not ruled out in this file.
-/

/- Golden -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A : Rot} {u v w : E3} {c : ℝ}

/-- The cosine of a short turn of a regular pentagon. -/
def shortCos (c : ℝ) := 309/1000 ≤ c ∧ 4*c^2+2*c-1 = 0

lemma shortCos.hi (t : shortCos c) : c ≤ 31/100 := by
  nlinarith only [t.1,t.2]

lemma shortCos.eq {b : ℝ} (t : shortCos c) (s : shortCos b) : c = b := by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (show 4*c+4*b+2 ≠ 0 by linarith only [t.1,s.1])
  rw [zero_mul]
  linarith only [t.2,s.2]

lemma turning (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : u ≠ 0) (e : A u = u) (o : ⟪v,u⟫ = 0) (nv : v ≠ 0) :
    4*(cosine A v)^2+2*cosine A v-1 = 0 := by
  have t : A v ≠ v := fun f => k.two (sq_of_fixed hu (not_multiple _ _ o nv) e f)
  have f := on_circle h k hu e o nv t
  have z : A^5 = 1 := by rw [← r,pow_orderOf_eq_one]
  have a := chord_inner f nv 5
  rw [z,show (1 : Rot) v = v from rfl,real_inner_self_eq_norm_sq] at a
  have b : cheb (cosine A v) 5 = 1 :=
    mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv)) (a.symm.trans (one_mul _).symm)
  have factor : (cosine A v-1)*(4*(cosine A v)^2+2*cosine A v-1)^2 = 0 := by
    norm_num [cheb] at b
    linarith only [b]
  have ne : cosine A v - 1 ≠ 0 := by
    intro g
    have w := chord_sq f nv 1
    rw [pow_one,cheb,sub_eq_zero.mp g,sub_self,mul_zero,zero_mul] at w
    exact t (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp w)))
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp factor).resolve_left ne)

lemma direct_power (h : direct A) (j : ℕ) : direct (A^j) := by
  induction j with
  | zero =>
    change LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3) = 1
    exact LinearMap.det_id
  | succ j ih =>
    rw [pow_succ]
    change LinearMap.det ((A^j).toLinearMap.comp A.toLinearMap) = 1
    rw [LinearMap.det_comp,h,ih,one_mul]

lemma short_generator (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : u ≠ 0) (e : A u = u) (o : ⟪v,u⟫ = 0) (nv : v ≠ 0) :
    ∃ j : ℕ, direct (A^j) ∧ improperOrder (A^j) ∧ orderOf (A^j) = 5 ∧
      shortCos (cosine (A^j) v) := by
  have c := turning h k r hu e o nv
  by_cases a : 309/1000 ≤ cosine A v
  · exact ⟨1,by rw [pow_one];exact ⟨h,k,r,a,c⟩⟩
  have b : cosine A v ≤ -809/1000 := by
    by_contra! n
    have bad := mul_pos (sub_pos.mpr n) (sub_pos.mpr (not_le.mp a))
    linarith only [bad,c]
  have d : orderOf (A^2) = 5 := by
    rw [orderOf_pow',r] <;> decide
  have m : improperOrder (A^2) := by
    rw [improperOrder,d]
    norm_num [permitted]
  have f := on_circle h k hu e o nv (fun g => k.two (sq_of_fixed hu (not_multiple _ _ o nv) e g))
  have q : cosine (A^2) v = cheb (cosine A v) 2 :=
    mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv))
      ((cosine_eq _ nv).trans (chord_inner f nv 2))
  refine ⟨2,direct_power h 2,m,d,?_,turning (direct_power h 2) m d hu (pow_point _ e 2) o nv⟩
  rw [q]
  norm_num [cheb]
  linarith only [b,c]

lemma peak (r : orderOf A = 5) (v w : E3) :
    ∃ j : ℕ, ∀ i : ℕ, ⟪(A^i) v,w⟫ ≤ ⟪(A^j) v,w⟫ := by
  obtain ⟨j,_,p⟩ := Set.exists_max_image (Set.Iio (5:ℕ)) (fun i => ⟪(A^i) v,w⟫)
    (Set.finite_Iio _) ⟨0,by decide⟩
  refine ⟨j,fun i => ?_⟩
  have e : A ^ (i%5) = A^i := by
    rw [← r,pow_mod_orderOf]
  rw [← e]
  exact p _ (Nat.mod_lt _ (by decide))

lemma swing_sq (h : direct A) (k : improperOrder A) (hu : u ≠ 0)
    (e : A u = u) (o : ⟪v,u⟫ = 0) (nv : v ≠ 0) :
    ‖swing A v‖^2 = 4*(1-(cosine A v)^2)*‖v‖^2 := by
  have f := on_circle h k hu e o nv (fun g => k.two (sq_of_fixed hu (not_multiple _ _ o nv) e g))
  rw [swing,← A.norm_map (A v-A.symm v),map_sub,A.apply_symm_apply,
    show A (A v) = (A^2) v from rfl,chord_sq f nv]
  simp only [cheb]
  ring

lemma inverse_four (r : orderOf A = 5) : A.symm = A^4 := by
  have e : A^4 * A = 1 := by
    rw [← pow_succ,show 4+1 = 5 from rfl,← r,pow_orderOf_eq_one]
  exact (eq_inv_of_mul_eq_one_left e).symm

lemma short_generator2 (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (t : A v ≠ v) :
    ∃ (j : ℕ) (c : ℝ), direct (A^j) ∧ improperOrder (A^j) ∧ orderOf (A^j) = 5 ∧
      (A^j) v ≠ v ∧ shortCos c ∧ ‖(A^j) v-v‖^2 ≤ 2*(1-c)*‖v‖^2 ∧
      ‖swing (A^j) v‖^2 = 2*(1+c)*‖(A^j) v-v‖^2 := by
  obtain ⟨u,n,b⟩ := has_axis h
  obtain ⟨w,g,d,_,p,q⟩ := strip A n b t
  obtain ⟨j,hj,kj,rj,m⟩ := short_generator h k r n b d g
  have f := pow_point _ b j
  have a : ‖(A^j) v-v‖^2 = 2*(1-cosine (A^j) w)*‖w‖^2 := by
    rw [q,norm_sub_sq_real,(A^j).norm_map,← cosine_eq _ g]
    ring
  refine ⟨j,_,hj,kj,rj,no_return h k t kj.ne,m,?_,?_⟩
  · rw [a]
    exact mul_le_mul_of_nonneg_left p (by linarith only [m.hi])
  have e : swing (A^j) v = swing (A^j) w := by
    have b := q (j*4)
    rw [pow_mul,← inverse_four rj] at b
    unfold swing
    rw [← sub_sub_sub_cancel_right _ _ v, q j,b,sub_sub_sub_cancel_right]
  rw [e,swing_sq hj kj n f d g,a]
  ring

end
end CrystalSites

/- Azimuth -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A B : Rot} {u v w z : E3} {c : ℝ}

lemma plane_sq (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (ov : ⟪v,u⟫ = 0) (oz : ⟪z,u⟫ = 0) (q : ⟪z,v⟫ = 0)
    (ow : ⟪w,u⟫ = 0) :
    ‖z‖^2 * (‖v‖^2 * ‖w‖^2 - ⟪v,w⟫^2) = ‖v‖^2 * ⟪z,w⟫^2 := by
  let p := ‖z‖^2 • (‖v‖^2 • w - ⟪v,w⟫ • v) - (‖v‖^2 * ⟪z,w⟫) • z
  have hp : p = 0 := by
    apply perp_last hu (not_multiple _ _ ov hv) oz q hz
    · simp only [p,inner_sub_left,real_inner_smul_left,ov,ow,oz]
      ring
    · simp only [p,inner_sub_left,real_inner_smul_left,q,real_inner_self_eq_norm_sq,real_inner_comm w v]
      ring
    simp only [p,inner_sub_left,real_inner_smul_left,show ⟪v,z⟫ = 0 by rw [real_inner_comm,q],real_inner_self_eq_norm_sq,
      real_inner_comm w z]
    ring
  have h : ⟪p,w⟫ = 0 := by rw [hp,inner_zero_left]
  simp only [p,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  linarith only [h]

lemma cosine_peak {P D J : ℝ} (gc : shortCos c)
    (f : 4*(1-c^2)*(P^2-J^2) = D^2)
    (up : D ≤ 2*(1-c)*J) (lo : -D ≤ 2*(1-c)*J) :
    809/1000*P ≤ J := by
  have b : 0 < 1-c := by linarith only [gc.hi]
  have e : 0 ≤ J := by
    by_contra! n
    linarith only [up,lo,mul_neg_of_pos_of_neg b n]
  have u := mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr lo)
  have v : (1+c)*P^2 ≤ 2*J^2 := by
    apply le_of_mul_le_mul_left _ b
    linarith only [u,f]
  by_contra! n
  have z := sq_lt_sq₀ e (e.trans n.le)
  linarith only [mul_le_mul_of_nonneg_right gc.1 (sq_nonneg P),v,z.mpr n,sq_nonneg P]

lemma cone_peak (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : u ≠ 0) (e : A u = u) (ov : ⟪v,u⟫ = 0) (nv : v ≠ 0) (ow : ⟪w,u⟫ = 0)
    (f : ∀ i : ℕ, ⟪(A^i) v,w⟫ ≤ ⟪v,w⟫) :
    809/1000 * (‖v‖*‖w‖) ≤ ⟪v,w⟫ := by
  obtain ⟨j,hj,kj,rj,t⟩ := short_generator h k r hu e ov nv
  have a := pow_point _ e j
  have b : (A^j) v ≠ v := fun g => kj.two (sq_of_fixed hu (not_multiple _ _ ov nv) a g)
  have p := plane_sq hu nv (swing_ne hj kj b) ov (swing_axis _ _ a) (swing_self _ _) ow
  rw [swing_sq hj kj hu a ov nv] at p
  have d : ⟪(A^j) v,w⟫ + ⟪(A^j).symm v,w⟫ = (2*cosine (A^j) v)*⟪v,w⟫ := by
    rw [← inner_add_left,on_circle hj kj hu a ov nv b,real_inner_smul_left]
  have l := f (j*4)
  rw [pow_mul,← inverse_four rj] at l
  apply cosine_peak (D:=⟪swing (A^j) v,w⟫) t
  · apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv))
    rw [mul_pow]
    linarith only [p]
  · rw [swing,inner_sub_left]
    linarith only [d,f j]
  rw [swing,inner_sub_left]
  linarith only [d,l]

lemma align (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : u ≠ 0) (e : A u = u) (ov : ⟪v,u⟫ = 0) (ow : ⟪w,u⟫ = 0) :
    ∃ j : ℕ, 809/1000 * (‖v‖*‖w‖) ≤ ⟪(A^j) v,w⟫ := by
  by_cases nv : v = 0
  · exact ⟨0,by simp [nv]⟩
  obtain ⟨j,f⟩ := peak r v w
  refine ⟨j,?_⟩
  nth_rw 1 [← (A^j).norm_map v]
  apply cone_peak h k r hu e (preserves_ortho _ (pow_point A e j) ov) (by simpa using nv) ow
  intro i
  have g := f (i+j)
  rw [pow_add] at g
  exact g

end
end CrystalSites

/- Latitude -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {A B : Rot} {u v w z : E3} {c : ℝ}

def flat (u v : E3) := v - ⟪v,u⟫ • u

lemma flat_orth (e : ‖u‖ = 1) (v : E3) : ⟪flat u v,u⟫ = 0 := by
  rw [flat,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,e]
  ring

lemma flat_sq (e : ‖u‖ = 1) (v : E3) : ‖flat u v‖^2 = ‖v‖^2-⟪v,u⟫^2 := by
  rw [flat,norm_sub_sq_real,norm_smul,e,mul_one,Real.norm_eq_abs,sq_abs,inner_smul_right]
  ring

lemma unit_ne (e : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.mp (by rw [e];norm_num)

lemma fixed_inner (A : Rot) (e : A u = u) (v : E3) : ⟪A v,u⟫ = ⟪v,u⟫ := by
  rw [← e,A.inner_map_map,e]

lemma flat_map (A : Rot) (e : A u = u) (v : E3) : A (flat u v) = flat u (A v) := by
  rw [flat,map_sub,map_smul,e,flat,fixed_inner A e]

lemma flat_ip (e : ‖u‖ = 1) (v w : E3) : ⟪flat u v,flat u w⟫ = ⟪v,w⟫-⟪v,u⟫*⟪w,u⟫ := by
  rw [flat,flat,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq,
    e,real_inner_comm u w]
  ring

lemma flat_diff (A : Rot) (e : A u = u) (v : E3) : A (flat u v)-flat u v = A v-v := by
  rw [flat,map_sub,map_smul,e,sub_sub_sub_cancel_right]

lemma align_bound (h : direct A) (k : improperOrder A) (r : orderOf A = 5)
    (hu : ‖u‖ = 1) (e : A u = u) (v w : E3) :
    ∃ j : ℕ, ‖(A^j) v-w‖^2 ≤ (⟪v,u⟫-⟪w,u⟫)^2 + (‖flat u v‖-‖flat u w‖)^2 +
      191/500*‖flat u v‖*‖flat u w‖ := by
  obtain ⟨j,b⟩ := align h k r (unit_ne hu) e (flat_orth hu v) (flat_orth hu w)
  rw [flat_map _ (pow_point A e j),flat_ip hu,fixed_inner _ (pow_point A e j)] at b
  refine ⟨j,?_⟩
  rw [norm_sub_sq_real,(A^j).norm_map]
  linarith only [b,flat_sq hu v,flat_sq hu w]

lemma at_unit (hu : ‖u‖ = 1) (d : ℝ) (v : E3) :
    ‖v-d • u‖^2 = ‖v‖^2 + d^2 - 2*d*⟪v,u⟫ := by
  rw [norm_sub_sq_real,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,inner_smul_right]
  ring

end
end CrystalSites

/- Cap -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {a b d p q r : ℝ}

lemma cap_high (hd : 0 < d) (ha : 309/1000*d ≤ a) (ha' : a ≤ 1/2*d)
    (s : 0 ≤ p) (e : p^2 = d^2-a^2) :
    86/100*d ≤ p ∧ p ≤ 96/100*d := by
  have f := pow_le_pow_left₀ (by linarith : 0 ≤ 309/1000*d) ha 2
  have g := pow_le_pow_left₀ (by linarith : 0 ≤ a) ha' 2
  constructor
  · apply (sq_le_sq₀ (by linarith) s).mp
    linarith only [e,g,sq_nonneg d]
  apply (sq_le_sq₀ s (by linarith)).mp
  linarith only [e,f,sq_nonneg d]

lemma cap_low (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ 1177/1000*d)
    (s : 0 ≤ q) (e : q^2 = r^2-b^2) (lo : (9/10*d)^2 ≤ r^2+d^2-2*d*b)
    (hi : r^2+d^2-2*d*b ≤ (1177/1000*d)^2) :
    307/1000*d ≤ b ∧ b ≤ 79/100*d ∧ 80/100*d ≤ q ∧ q ≤ 1177/1000*d := by
  have f := pow_le_pow_left₀ hd.le hr 2
  have g := pow_le_pow_left₀ (hd.le.trans hr) hr' 2
  have h1 : 307/1000*d ≤ b := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hi,f,sq_nonneg d]
  have h2 : b ≤ 79/100*d := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [lo,g,sq_nonneg d]
  refine ⟨h1,h2,?_,?_⟩
  · apply (sq_le_sq₀ (by linarith) s).mp
    rcases le_total b (119/200*d) with t|t
    · linarith only [e,f,pow_le_pow_left₀ (by linarith : 0 ≤ b) t 2,sq_nonneg d]
    have l : d-b ≤ 81/200*d := by linarith only [t]
    linarith only [e,lo,pow_le_pow_left₀ (by linarith : 0 ≤ d-b) l 2,sq_nonneg d]
  apply (sq_le_sq₀ s (by linarith)).mp
  linarith only [e,g,sq_nonneg b]

lemma cap_gap (hd : 0 < d) (ha : 309/1000*d ≤ a) (ha' : a ≤ 1/2*d)
    (sp : 0 ≤ p) (ep : p^2 = d^2-a^2) (hr : d ≤ r) (hr' : r ≤ 1177/1000*d)
    (sq : 0 ≤ q) (eq : q^2 = r^2-b^2) (lo : (9/10*d)^2 ≤ r^2+d^2-2*d*b)
    (hi : r^2+d^2-2*d*b ≤ (1177/1000*d)^2) :
    (b-a)^2+(q-p)^2+191/500*q*p < (9/10*d)^2 := by
  obtain ⟨hp,hp'⟩ := cap_high hd ha ha' sp ep
  obtain ⟨hb,hb',hq,hq'⟩ := cap_low hd hr hr' sq eq lo hi
  have h : (b-a)^2 ≤ (482/1000*d)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by linarith : 0 < 482/1000*d)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have g : (q-p)^2 ≤ (318/1000*d)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by linarith : 0 < 318/1000*d)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith only [h,g,mul_le_mul hq' hp' sp (sq.trans hq'),sq_pos_of_pos hd]

end
end CrystalSites

/- Axial -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

lemma axial_plus (g : hostile X y B) (f : B (y-x) = y-x)
    (hv : x+v ∈ X) (d : ‖v-(y-x)‖ ≤ 2) (j : ℕ) : x+(B^j) v ∈ X := by
  have e : x+v-y = v-(y-x) := by abel
  have p : dist (x+v) y ≤ 2 := by rw [dist_eq_norm,e];exact d
  have h := (local_power g.1 hv p j).1
  rw [about,e,map_sub,pow_point _ f,show y+((B^j) v-(y-x)) = x+(B^j) v by abel] at h
  exact h

lemma Best.axial_min (b : Best X x y t) (ht : 10 ≤ t) (g : hostile X y B)
    (f : B (y-x) = y-x) (hv : x+v ∈ X) (d : ‖v-(y-x)‖ ≤ 2) (n : B v ≠ v) :
    dist y x ≤ ‖v‖ ∧ 9/10*dist y x ≤ ‖v-(y-x)‖ := by
  obtain ⟨A,h,_⟩ := b.pair.2.2.2
  have nv : v ≠ 0 := by rintro rfl;exact n (map_zero _)
  constructor
  · by_contra! r
    have p (j : ℕ) : A ((B^j) v) = (B^j) v := by
      have c : dist (x+(B^j) v) x < dist y x := by
        rw [dist_comm,dist_self_add_right,(B^j).norm_map]
        exact r
      have a := b.none_nearer ht A h _ (axial_plus g f hv d j) c
      rwa [add_sub_cancel_left] at a
    have s : B v ∉ ℝ ∙ v := by
      intro k
      obtain ⟨c,m⟩ := Submodule.mem_span_singleton.mp k
      have e := congrArg norm m
      rw [norm_smul,Real.norm_eq_abs,B.norm_map] at e
      have u := mul_right_cancel₀ (norm_ne_zero_iff.mpr nv) (e.trans (one_mul _).symm)
      rcases abs_choice c with a|a
      · rw [show c = 1 by linarith,one_smul] at m
        exact n m.symm
      rw [show c = -1 by linarith,neg_one_smul] at m
      exact move_twice g.direct_ok g.2 n (by rw [← m,map_neg,← m,neg_neg])
    exact h.2.two (sq_of_fixed nv s (p 0) (by simpa using p 1))
  have e : x+v-y = v-(y-x) := by abel
  have q : edgePair X y (x+v) := by
    refine ⟨b.pair.2.1,hv,by rw [dist_eq_norm,e];exact d,B,g,?_⟩
    rw [e,map_sub,f]
    exact fun j => n (sub_left_inj.mp j)
  have w := b.sharp y _ q
  rw [dist_eq_norm (x+v) y,e] at w
  apply le_of_mul_le_mul_left _ (by linarith only [ht] : 0 < t)
  linarith only [w,mul_le_mul_of_nonneg_right ht b.pair.pos.le]

lemma Best.radial (b : Best X x y t) (ht : 10 ≤ t) (g : hostile X y B)
    (f : B (y-x) = y-x) (h : hostile X x A) (i : ℕ)
    (hv : x+v ∈ X) (d : ‖v‖ ≤ 2) (lo : dist y x ≤ ‖v‖)
    (near : ‖v-(A^i) (y-x)‖ < 9/10*dist y x) :
    ∃ c : ℝ, 1 ≤ c ∧ c*dist y x = ‖v‖ ∧ v = c • (A^i) (y-x) := by
  let w := (A^i).symm v
  have base : (A^i) w = v := (A^i).apply_symm_apply v
  have a : x+w ∈ X := by
    have e := local_reverse h.1 hv (by rw [dist_comm,dist_self_add_right];exact d) i
    rwa [about,add_sub_cancel_left] at e
  have l : ‖w-(y-x)‖ < 9/10*dist y x := by
    rw [← (A^i).norm_map (w-(y-x)),map_sub,base]
    exact near
  have e : B w = w := by
    by_contra n
    exact l.not_ge (b.axial_min ht g f a
      (by linarith only [l,b.pair.2.2.1]) n).2
  have ne : y-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp b.pair.pos)
  have p : w ∈ ℝ ∙ (y-x) := by
    by_contra n
    exact g.2.two (sq_of_fixed ne n f e)
  obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp p
  have o : 0 < c := by
    rw [← r,show c • (y-x)-(y-x) = (c-1) • (y-x) by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,← dist_eq_norm] at l
    have z : |c-1| < 9/10 := lt_of_mul_lt_mul_right l b.pair.pos.le
    linarith only [(abs_lt.mp z).1]
  have eq : c*dist y x = ‖v‖ := by
    rw [dist_eq_norm,← abs_of_pos o,← Real.norm_eq_abs,← norm_smul,r]
    exact (A^i).symm.norm_map _
  refine ⟨c,?_,eq,?_⟩
  · exact le_of_mul_le_mul_right (by rw [one_mul,eq];exact lo) b.pair.pos
  rw [← base,← r,map_smul]

lemma ray_chord (A : Rot) (u : E3) {c : ℝ} (h : 1 ≤ c) : ‖A u-u‖ ≤ ‖c • A u-u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have e := norm_sub_sq_real (A u) u
  rw [A.norm_map] at e
  rw [norm_sub_sq_real (c • A u),norm_smul,Real.norm_eq_abs,A.norm_map,mul_pow,sq_abs,
    real_inner_smul_left]
  linarith only [e,mul_nonneg (sub_nonneg.mpr h) (sq_nonneg ‖A u-u‖),
    congrArg (fun a : ℝ => (c-1)*a) e,sq_nonneg ((c-1)*‖u‖)]

lemma align_cap (h : direct B) (k : improperOrder B) (r : orderOf B = 5)
    (hu : u ≠ 0) (e : B u = u) (p : ‖u‖ ≤ 2) (q : ‖w‖ = ‖u‖)
    (s : ‖w-u‖^2 ≤ 2*(1-309/1000)*‖u‖^2) (l : 2 < ‖w-u‖)
    (r1 : ‖u‖ ≤ ‖v‖) (r2 : ‖v‖ ≤ 2) (r3 : 9/10*‖u‖ ≤ ‖v-u‖)
    (r4 : ‖v-u‖ ≤ 2) :
    ∃ j : ℕ, ‖(B^j) v - w‖ < 9/10*‖u‖ := by
  let n := ‖u‖⁻¹ • u
  have nn : ‖n‖ = 1 := norm_smul_inv_norm hu
  have unit : ‖u‖ • n = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  have ip (z : E3) := at_unit nn ‖u‖ z
  simp only [unit] at ip
  have o : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have lo : 309/1000*‖u‖ ≤ ⟪w,n⟫ := by
    apply le_of_mul_le_mul_left _ o
    linarith only [s,ip w,congrArg (fun a : ℝ => a^2) q]
  have hi : ⟪w,n⟫ ≤ 1/2*‖u‖ := by
    apply le_of_mul_le_mul_left _ o
    linarith only [ip w,congrArg (fun a : ℝ => a^2) q,pow_le_pow_left₀ o.le (p.trans l.le) 2]
  have b : 2 ≤ 1177/1000*‖u‖ := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    linarith only [pow_le_pow_left₀ (by norm_num) l.le 2,s,sq_nonneg ‖u‖]
  obtain ⟨j,m⟩ := align_bound h k r nn (by unfold n;rw [map_smul,e]) v w
  refine ⟨j,(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (m.trans_lt ?_)⟩
  apply cap_gap o lo hi (norm_nonneg _) (by rw [flat_sq nn,q]) r1 (r2.trans b)
    (norm_nonneg _) (flat_sq nn v)
  · rw [← ip v]
    exact pow_le_pow_left₀ (by positivity) r3 2
  rw [← ip v]
  exact pow_le_pow_left₀ (norm_nonneg _) (r4.trans b) 2

end
end CrystalSites

/- Visible -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

theorem Best.axial_visible (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (h : hostile X x A) (a : A (y-x) ≠ y-x) (g : hostile X y B)
    (f : B (y-x) = y-x) (i : ℕ)
    (size : ‖(A^i) (y-x)-(y-x)‖^2 ≤ 2*(1-309/1000)*‖y-x‖^2) :
    ‖(A^i) (y-x)-(y-x)‖ ≤ 2 := by
  by_contra! l
  have p := b.pair.2.2.1
  have big : 17/10 ≤ dist y x := by
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    linarith only [size,pow_le_pow_left₀ (by norm_num) l.le 2]
  have bf : B (x-y) = x-y := by rw [← neg_sub y x,map_neg,f]
  obtain ⟨z,m,r1,r2,_,e⟩ := lens pack cover g.2 bf a (b.none_nearer ht A h) p big
  have d : ‖(z-x)-(y-x)‖ ≤ 2 := by rwa [sub_sub_sub_cancel_right,← dist_eq_norm]
  have v : x+(z-x) ∈ X := by rwa [add_sub_cancel]
  have c : B (z-x) ≠ z-x := by
    intro k
    exact e (by rw [← sub_sub_sub_cancel_right z y x,map_sub,k,f])
  obtain ⟨q1,q2⟩ := b.axial_min ht g f v d c
  have o := (b.tip ht pack cover).2.2 B g
  have nv : y-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp b.pair.pos)
  rw [dist_eq_norm] at p r1 q1 q2
  obtain ⟨j,jb⟩ := align_cap g.direct_ok g.2 o nv f p ((A^i).norm_map _) size l q1 r1 q2 d
  rw [← dist_eq_norm y x] at jb q1
  obtain ⟨c,hc,_,eq⟩ := b.radial ht g f h i (axial_plus g f v d j)
    (by rw [(B^j).norm_map];exact r1) (by rw [(B^j).norm_map];exact q1) jb
  have t := ray_chord (A^i) (y-x) hc
  have u : ‖(B^j) (z-x)-(y-x)‖ = ‖(z-x)-(y-x)‖ := by
    conv => rhs; rw [← (B^j).norm_map ((z-x)-(y-x)),map_sub,pow_point B f j]
  rw [← eq,u] at t
  exact l.not_ge (t.trans d)

lemma same_latitude (h : direct B) (k : improperOrder B) (r : orderOf B = 5)
    (hu : u ≠ 0) (e : B u = u) (q : ‖w‖ = ‖u‖) (p : ‖v‖ = ‖u‖)
    (s : ‖w-u‖ = ‖v-u‖) :
    ∃ j : ℕ, ‖(B^j) v-w‖ < 9/10*‖u‖ := by
  let n := ‖u‖⁻¹ • u
  have nn : ‖n‖ = 1 := norm_smul_inv_norm hu
  have unit : ‖u‖ • n = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  have ip (z : E3) := at_unit nn ‖u‖ z
  simp only [unit] at ip
  have o : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have a := ip w
  rw [s,q,ip v,p] at a
  have he : ⟪v,n⟫ = ⟪w,n⟫ := by
    apply mul_left_cancel₀ o.ne'
    linarith only [a]
  have ef : ‖flat n v‖ = ‖flat n w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [flat_sq nn v,flat_sq nn w,he,p,q]
  obtain ⟨j,m⟩ := align_bound h k r nn (by unfold n;rw [map_smul,e]) v w
  refine ⟨j,(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (m.trans_lt ?_)⟩
  rw [he,ef,sub_self,sub_self]
  have ss := flat_sq nn w
  rw [q] at ss
  linarith only [ss,sq_nonneg ⟪w,n⟫,sq_pos_of_pos o]

lemma Best.axial_sphere (b : Best X x y t) (ht : 10 ≤ t)
    (h : hostile X x A) (g : hostile X y B) (o : orderOf B = 5)
    (f : B (y-x) = y-x) (i : ℕ)
    (hv : x+v ∈ X) (d : ‖v‖ = dist y x) (e : ‖v-(y-x)‖ ≤ 2)
    (same : ‖(A^i) (y-x)-(y-x)‖ = ‖v-(y-x)‖) :
    ∃ j : ℕ, (B^j) v = (A^i) (y-x) := by
  have nv : y-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp b.pair.pos)
  obtain ⟨j,p⟩ := same_latitude g.direct_ok g.2 o nv f ((A^i).norm_map _)
    (by rw [d,dist_eq_norm]) same
  rw [← dist_eq_norm y x] at p
  have q : ‖(B^j) v‖ = dist y x := ((B^j).norm_map _).trans d
  obtain ⟨c,_,r,k⟩ := b.radial ht g f h i (axial_plus g f hv e j)
    (q.trans_le b.pair.2.2.1) q.ge p
  have a : c = 1 := mul_right_cancel₀ b.pair.pos.ne' ((r.trans q).trans (one_mul _).symm)
  exact ⟨j,by rw [k,a,one_smul]⟩

end
end CrystalSites

/- Icosa -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

lemma power_five (r : orderOf B = 5) {j : ℕ} (n : B^j ≠ 1) : orderOf (B^j) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by rw [← pow_mul,mul_comm,pow_mul,← r,pow_orderOf_eq_one,one_pow]) n

lemma order_not_allowed (o : orderOf B = 5) : improperOrder B := by
  rw [improperOrder,o]
  norm_num [permitted]

lemma golden_slope {c a p : ℝ} (t : shortCos c) (g : 4*a^2+2*a-1 = 0)
    (pd : 0 < d) (p1 : p < d) (p0 : -d ≤ p)
    (f : 2*(1+c)*(d^2+d^2-2*d*p) = 2*(1-a)*(d^2-p^2)) :
    0 < p ∧ 5*p^2 = d^2 := by
  have s : 2*(1+c)*d = (1-a)*(d+p) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr p1.ne')
    linarith only [f]
  have h : c ≠ a := by
    rintro rfl
    linarith only [s,pd,mul_pos (show 0 < c by linarith only [t.1]) pd,
      mul_nonneg (show 0 ≤ c by linarith only [t.1]) (show 0 ≤ d+p by linarith only [p0]),p1]
  have eq : a = -1/2-c := by
    have b : 4*(a+c)+2 = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h.symm)
      rw [zero_mul]
      linarith only [g,t.2]
    linarith only [b]
  rw [eq] at s
  have rel : (3/2+c)*p = (1/2+c)*d := by linarith only [s]
  have n : 0 < 3/2+c := by linarith only [t.1]
  constructor
  · apply pos_of_mul_pos_right _ n.le
    rw [rel]
    exact mul_pos (by linarith only [t.1]) pd
  apply mul_left_cancel₀ (pow_ne_zero 2 n.ne')
  rw [← mul_assoc, mul_comm ((3/2+c)^2) _,mul_assoc,← mul_pow,rel,mul_pow]
  linarith only [congrArg (fun b : ℝ => b*d^2) t.2]

lemma five_spin (h : direct B) (o : orderOf B = 5)
    (hu : ‖u‖ = 1) (e : B u = u) {j : ℕ} (m : (B^j) v = w) (z : w ≠ v) :
    ∃ a : ℝ, 4*a^2+2*a-1 = 0 ∧
      ‖w-v‖^2 = 2*(1-a)*(‖v‖^2-⟪v,u⟫^2) := by
  have n : B^j ≠ 1 := by
    intro c
    rw [c] at m
    exact z m.symm
  have r := power_five o n
  have f := pow_point _ e j
  have x := flat_diff (B^j) f v
  have t : flat u v ≠ 0 := by
    intro c
    rw [c,map_zero,sub_self,m] at x
    exact z (sub_eq_zero.mp x.symm)
  refine ⟨_,turning (direct_power h j) (order_not_allowed r) r (unit_ne hu) f (flat_orth hu v) t,?_⟩
  rw [m] at x
  rw [← x,norm_sub_sq_real,(B^j).norm_map,← cosine_eq _ t,← flat_sq hu v]
  ring

lemma icosa_slope {c : ℝ} (g : shortCos c)
    (h : direct B) (o : orderOf B = 5) (hu : u ≠ 0) (e : B u = u)
    {j : ℕ} (m : (B^j) v = w) (z : w ≠ v) (l : ‖v‖ = ‖u‖)
    (d : ‖w-v‖^2 = 2*(1+c)*‖v-u‖^2) :
    0 < ⟪v,u⟫ ∧ 5*⟪v,u⟫^2 = (‖u‖^2)^2 := by
  let n := ‖u‖⁻¹ • u
  have nn : ‖n‖ = 1 := norm_smul_inv_norm hu
  have unit : ‖u‖ • n = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  have ip := at_unit nn ‖u‖ v
  rw [unit,l] at ip
  obtain ⟨a,g1,f⟩ := five_spin h o nn (by unfold n;rw [map_smul,e]) m z
  rw [l] at f
  have o := norm_pos_iff.mpr hu
  have a0 : -‖u‖ ≤ ⟪v,n⟫ := by
    have s := norm_add_sq_real v u
    have b : ⟪v,u⟫ = ‖u‖*⟪v,n⟫ := by rw [← inner_smul_right,unit]
    rw [l,b] at s
    apply le_of_mul_le_mul_left _ o
    linarith only [s,sq_nonneg ‖v+u‖]
  have a1 : ⟪v,n⟫ < ‖u‖ := by
    have r : 0 < ‖v-u‖^2 := by
      have k := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr z))
      rw [d] at k
      exact pos_of_mul_pos_right k (by linarith only [g.1])
    apply lt_of_mul_lt_mul_left _ o.le
    linarith only [r,ip]
  rw [ip] at d
  have b : ⟪v,u⟫ = ‖u‖*⟪v,n⟫ := by rw [← inner_smul_right,unit]
  obtain ⟨p,q⟩ := golden_slope g g1 o a1 a0 (d.symm.trans f)
  rw [b]
  refine ⟨mul_pos o p,?_⟩
  rw [mul_pow,mul_left_comm,q]
  ring

end
end CrystalSites

/- Crown -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

def goldenAngle (u v : E3) := 0 < ⟪v,u⟫ ∧ 5*⟪v,u⟫^2 = (‖u‖^2)^2

/-- Short-step vectors from a pentagonal axis fixing the chosen center. -/
theorem Best.axial_angle (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (h : hostile X x A) (a : A (y-x) ≠ y-x) (g : hostile X y B)
    (f : B (y-x) = y-x) :
    ∃ (i j : ℕ) (c : ℝ), orderOf (A^i) = 5 ∧ shortCos c ∧
      ‖(A^i) (y-x)-(y-x)‖ ≤ 2 ∧
      ‖swing (A^i) (y-x)‖^2 = 2*(1+c)*‖(A^i) (y-x)-(y-x)‖^2 ∧
      (B^j) ((A^i).symm (y-x)) = (A^i) (y-x) ∧
      goldenAngle (y-x) ((A^i) (y-x)) := by
  have z := (b.center ht).2.2 A h
  have o := (b.tip ht pack cover).2.2 B g
  obtain ⟨i,c,hi,ki,oi,n,m,l,p⟩ := short_generator2 h.direct_ok h.2 z a
  have q : ‖(A^i) (y-x)-(y-x)‖ ≤ 2 := b.axial_visible ht pack cover h a g f i
    (by linarith only [l,mul_le_mul_of_nonneg_right m.1 (sq_nonneg ‖y-x‖)])
  have hv := local_reverse h.1 b.pair.2.1 b.pair.2.2.1 i
  have eq := radius_flip (A^i) (y-x)
  obtain ⟨j,e⟩ := b.axial_sphere ht h g o f i hv
    (by rw [(A^i).symm.norm_map,dist_eq_norm]) (eq.trans_le q) eq.symm
  refine ⟨i,j,c,oi,m,q,p,e,?_⟩
  have nv : y-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp b.pair.pos)
  have w := icosa_slope m g.direct_ok o nv f e (sub_ne_zero.mp (swing_ne hi ki n))
    ((A^i).symm.norm_map _) (by rw [eq];exact p)
  unfold goldenAngle
  rw [(A^i).inner_map_eq_flip,real_inner_comm ((A^i).symm (y-x)) (y-x)]
  exact w

end
end CrystalSites

/- Reflection -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

lemma rim_step {c : ℝ} (h : direct A) (k : improperOrder A) (n : A u ≠ u)
    (p : ‖swing A u‖^2 = 2*(1+c)*‖A u-u‖^2) :
    A (A u) = (1+2*c) • (A u-u) + A.symm u := by
  obtain ⟨v,e,f⟩ := has_axis h
  have o := shift_ortho A f u
  have q := sub_ne_zero.mpr n
  have b : A (A u-u) ≠ A u-u :=
    fun g => k.two (sq_of_fixed e (not_multiple _ _ o q) f g)
  have t := on_circle h k e f o q b
  have s : ‖A (A u-u)+(A u-u)‖^2 = ‖swing A u‖^2 := by
    rw [map_sub,sub_add_sub_cancel,swing,← A.norm_map (A u-A.symm u),map_sub,A.apply_symm_apply]
  rw [p,norm_add_sq_real,A.norm_map] at s
  have y : cosine A (A u-u) = c := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr q))
    rw [cosine_eq A q]
    linarith only [s]
  rw [y,map_sub,map_sub,A.symm_apply_apply] at t
  rw [add_smul,one_smul,← t]
  abel

lemma golden_formula {c p : ℝ} (t : shortCos c) (hp : 0 < p) (g : 5*p^2 = 1) :
    (3+2*c)*p = 1+2*c := by
  apply (sq_eq_sq₀ (by have := t.1; positivity) (by linarith only [t.1])).mp
  rw [mul_pow]
  linarith only [t.2,congrArg (fun b : ℝ => (3+2*c)^2*b) g]

lemma tilt_factor {c p a : ℝ} (t : shortCos c) (hp : 0 < p) (g : 5*p^2 = 1)
    (j : (1-a)*(1-p^2) = 2*(1+c)*(1-p)) :
    2*a = -(1+2*c) ∧ (2-2*a)*p = 1+2*c := by
  have f := golden_formula t hp g
  have s : (1-a)*(1+p) = 2*(1+c) := by
    apply mul_right_cancel₀ (show 1-p ≠ 0 by intro e; rw [← sub_eq_zero.mp e] at g; norm_num at g)
    linarith only [j]
  have r : 2*a = -(1+2*c) := by
    apply mul_right_cancel₀ (show 1+p ≠ 0 by linarith only [hp])
    linarith only [s,f]
  exact ⟨r,by rw [r];linarith only [f]⟩

lemma split_golden (g : goldenAngle u v) (h : ‖v‖ = ‖u‖) :
    ∃ p : ℝ, 0 < p ∧ 5*p^2 = 1 ∧ ⟪v,u⟫ = p*‖u‖^2 ∧ ⟪v - p • u,u⟫ = 0 ∧
    ‖v-p • u‖^2 = (1-p^2)*‖u‖^2 ∧ ‖v-u‖^2 = 2*(1-p)*‖u‖^2 := by
  have nu : u ≠ 0 := by
    intro e
    have j := g.1
    rw [e,inner_zero_right] at j
    exact lt_irrefl _ j
  let p := ⟪v,u⟫ / ‖u‖^2
  have s := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nu)
  have eq : ⟪v,u⟫ = p*‖u‖^2 := (div_mul_cancel₀ _ s.ne').symm
  refine ⟨p,div_pos g.1 s,?_,eq,?_,?_,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 s.ne')
    rw [mul_assoc,← mul_pow,← eq,one_mul,g.2]
  · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,eq,sub_self]
  · rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_right,h,eq]
    ring
  rw [norm_sub_sq_real,h,eq]
  ring

lemma rim_back {c : ℝ} (h : direct B) (k : improperOrder B) (e : B u = u)
    (t : shortCos c) (g : goldenAngle u v) (l : ‖v‖ = ‖u‖) (n : v ≠ B.symm v)
    (s : ‖v-B.symm v‖^2 = 2*(1+c)*‖v-u‖^2) :
    B v + B.symm v = -((1+2*c) • (v-u)) := by
  obtain ⟨p,hp,gp,_,o,ep,eq⟩ := split_golden g l
  have nv : u ≠ 0 := by
    intro f
    have z := g.1
    rw [f,inner_zero_right] at z
    exact lt_irrefl _ z
  have r : B (v-p • u) ≠ v-p • u := by
    rw [map_sub,map_smul,e]
    exact fun f => n (B.eq_symm_apply.mpr (sub_left_inj.mp f))
  have z : v-p • u ≠ 0 := by intro f;exact r (by rw [f,map_zero])
  have a := on_circle h k nv e o z r
  let b := cosine B (v-p • u)
  have f : (1-b)*(1-p^2) = 2*(1+c)*(1-p) := by
    have y : ‖B (v-p • u)-(v-p • u)‖^2 = ‖v-B.symm v‖^2 := by
      rw [map_sub,map_smul,e,sub_sub_sub_cancel_right,← B.norm_map (v-B.symm v),map_sub,
        B.apply_symm_apply]
    rw [s,eq,norm_sub_sq_real,B.norm_map,← cosine_eq _ z,ep] at y
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv))
    unfold b
    linarith only [y]
  obtain ⟨x,y⟩ := tilt_factor t hp gp f
  change B (v-p • u) + B.symm (v-p • u) = (2*b) • (v-p • u) at a
  rw [map_sub,map_smul,e,map_sub,map_smul,backward_fixed _ e] at a
  have d : B v + B.symm v = (2*b) • v + ((2-2*b)*p) • u := by
    rw [mul_smul (2-2*b) p,sub_smul,(show (2:ℝ) • (p • u) = p • u+p • u from two_smul _ _)]
    rw [smul_sub] at a
    rw [← sub_add_cancel ((2*b) • v) ((2*b) • (p • u)),← a]
    abel
  rw [d,y,x,neg_smul,smul_sub]
  abel

lemma second_is_negative {c : ℝ}
    (h : direct A) (k : improperOrder A) (n : A u ≠ u)
    (p : ‖swing A u‖^2 = 2*(1+c)*‖A u-u‖^2)
    (hb : direct B) (kb : improperOrder B) (e : B u = u)
    (t : shortCos c) (g : goldenAngle u (A u)) (q : B (A.symm u) = A u) :
    B (A u) = -(A (A u)) := by
  have i : B.symm (A u) = A.symm u := B.symm_apply_eq.mpr q.symm
  have v : A u ≠ B.symm (A u) := by rw [i]; exact sub_ne_zero.mp (swing_ne h k n)
  have s := rim_back hb kb e t g (A.norm_map _) v (by rw [i];exact p)
  rw [i] at s
  rw [rim_step h k n p,neg_add,← s]
  abel

end
end CrystalSites

/- Opposite -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

def opposite (x y : E3) := x + -(y-x)

lemma opposite_sub (x y : E3) : opposite x y - x = -(y-x) := add_sub_cancel_left _ _

lemma opposite_dist (x y : E3) : dist (opposite x y) x = dist y x := by
  rw [dist_eq_norm,opposite_sub,norm_neg,dist_eq_norm]

lemma Best.again (b : Best X x y t) (h : hostile X x A) (m : z ∈ X)
    (d : dist z x = dist y x) (n : A (z-x) ≠ z-x) : Best X x z t := by
  refine ⟨⟨b.pair.1,m,d.trans_le b.pair.2.2.1,A,h,n⟩,b.clear,fun u v e => ?_⟩
  rw [d]
  exact b.sharp _ _ e

lemma negate_to_origin (g : A ∈ localRotations X 1 x)
    (d : dist y x ≤ 2) {i : ℕ} (a : x + -((A^i) (y-x)) ∈ X) :
    opposite x y ∈ X := by
  have k : dist (x + -((A^i) (y-x))) x ≤ 2 := by
    rw [dist_comm,dist_self_add_right,norm_neg,(A^i).norm_map,← dist_eq_norm]
    exact d
  have b := local_reverse g a k i
  rw [about,add_sub_cancel_left,map_neg,(A^i).symm_apply_apply] at b
  exact b

theorem Best.antipode (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (h : hostile X x A) (a : A (y-x) ≠ y-x) (g : hostile X y B)
    (f : B (y-x) = y-x) : Best X x (opposite x y) t := by
  obtain ⟨i,j,c,oi,t1,l,p,q,m⟩ := b.axial_angle ht pack cover h a g f
  have n := no_return h.direct_ok h.2 a (order_not_allowed oi).ne
  have e : B^j ≠ 1 := by
    intro eq
    rw [eq] at q
    exact sub_ne_zero.mp (swing_ne (direct_power h.direct_ok i) (order_not_allowed oi) n) q.symm
  have o := power_five ((b.tip ht pack cover).2.2 B g) e
  have w := second_is_negative (direct_power h.direct_ok i) (order_not_allowed oi) n p
    (direct_power g.direct_ok j) (order_not_allowed o) (pow_point _ f j) t1 m q
  have d := b.pair.2.2.1
  have v := axial_plus g f (v:=(A^i) (y-x)) (local_power h.1 b.pair.2.1 d i).1 l j
  rw [w] at v
  have v' : x + -((A^(i+i)) (y-x)) ∈ X := by rw [pow_add];exact v
  apply b.again h (negate_to_origin h.1 d v') (opposite_dist x y)
  rw [opposite_sub,map_neg]
  exact fun k => a (neg_injective k)

end
end CrystalSites

/- FiveAxis -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

lemma swing_parallel (h : direct A) (k : improperOrder A) (hu : u ≠ 0)
    (e : A u = u) (g : B u = u) (ov : ⟪v,u⟫ = 0) (nv : v ≠ 0)
    (hb : direct B) (kb : improperOrder B) (a : cosine A v = cosine B v) :
    A v = B v ∨ A v = B.symm v := by
  have n : A v ≠ v := fun f => k.two (sq_of_fixed hu (not_multiple _ _ ov nv) e f)
  have m : B v ≠ v := fun f => kb.two (sq_of_fixed hu (not_multiple _ _ ov nv) g f)
  have f := on_circle h k hu e ov nv n
  have z := on_circle hb kb hu g ov nv m
  rw [a,← z] at f
  have p := swing_ne hb kb m
  obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp (perp_span hu (not_multiple _ _ ov nv)
    (swing_axis _ _ g) (swing_self _ _) p (swing_axis _ _ e) (swing_self _ _))
  have j : ‖swing A v‖ = ‖swing B v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [swing_sq h k hu e ov nv,swing_sq hb kb hu g ov nv,a]
  rw [← r,norm_smul,Real.norm_eq_abs] at j
  have l := mul_right_cancel₀ (norm_ne_zero_iff.mpr p) (j.trans (one_mul _).symm)
  unfold swing at r
  rcases abs_choice c with a|a
  · rw [show c = 1 by linarith,one_smul] at r
    left
    apply (smul_right_injective E3 (by norm_num : (2:ℝ) ≠ 0))
    simp only [two_smul]
    calc A v + A v = (A v + A.symm v) + (A v-A.symm v) := by abel
         _ = _ := by rw [f,← r];abel
  rw [show c = -1 by linarith,neg_one_smul] at r
  right
  apply (smul_right_injective E3 (by norm_num : (2:ℝ) ≠ 0))
  simp only [two_smul]
  calc A v + A v = (A v + A.symm v) + (A v-A.symm v) := by abel
       _ = _ := by rw [f,← r];abel

lemma same_fifth_flat (h : direct A) (r : orderOf A = 5) (hu : u ≠ 0)
    (e : A u = u) (g : B u = u) (ov : ⟪v,u⟫ = 0) (nv : v ≠ 0)
    (hb : direct B) (o : orderOf B = 5) :
    ∃ i : ℕ, A v = (B^i) v := by
  have k := order_not_allowed r
  have kb := order_not_allowed o
  obtain ⟨i,d,t,b,z⟩ : ∃ i : ℕ, direct (B^i) ∧ improperOrder (B^i) ∧ orderOf (B^i) = 5 ∧
      cosine A v = cosine (B^i) v := by
    by_cases a : cosine A v = cosine B v
    · exact ⟨1,by rw [pow_one];exact ⟨hb,kb,o,a⟩⟩
    have f := on_circle hb kb hu g ov nv (fun c => kb.two (sq_of_fixed hu (not_multiple _ _ ov nv) g c))
    have s := power_five o kb.two
    refine ⟨2,direct_power hb 2,order_not_allowed s,s,?_⟩
    have p := turning hb kb o hu g ov nv
    have q := turning h k r hu e ov nv
    have rel : 4*(cosine A v + cosine B v)+2 = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr a)
      rw [zero_mul]
      linarith only [p,q]
    have q : cosine (B^2) v = cheb (cosine B v) 2 :=
      mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nv))
        ((cosine_eq _ nv).trans (chord_inner f nv 2))
    rw [q]
    norm_num [cheb]
    linarith only [p,rel]
  rcases swing_parallel h k hu e (pow_point _ g i) ov nv d t z with j|j
  · exact ⟨i,j⟩
  exact ⟨i*4,by rw [pow_mul,← inverse_four b,j]⟩

lemma same_fifth (h : direct A) (r : orderOf A = 5) (hu : u ≠ 0)
    (e : A u = u) (g : B u = u) (hb : direct B) (o : orderOf B = 5)
    (j : ℕ) (v : E3) : ∃ i : ℕ, (A^j) v = (B^i) v := by
  by_cases n : (A^j) v = v
  · exact ⟨0,n⟩
  have ne : A^j ≠ 1 := fun c => n (by rw [c];rfl)
  let b := ‖u‖⁻¹ • u
  have p : ‖b‖ = 1 := norm_smul_inv_norm hu
  have k : (A^j) b = b := by unfold b;rw [map_smul,pow_point A e j]
  have l : B b = b := by unfold b;rw [map_smul,g]
  have t : flat b v ≠ 0 := by
    intro f
    have a := flat_diff _ k v
    rw [f,map_zero,sub_self] at a
    exact n (sub_eq_zero.mp a.symm)
  obtain ⟨i,z⟩ := same_fifth_flat (direct_power h j) (power_five r ne) (unit_ne p)
    k l (flat_orth p v) t hb o
  refine ⟨i,sub_left_inj.mp (show (A^j) v-v = (B^i) v-v from ?_)⟩
  rw [← flat_diff _ k v,z,flat_diff _ (pow_point _ l i)]

end
end CrystalSites

/- Shell -/
namespace CrystalSites
open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace
noncomputable section

variable {X : Set E3} {r t d : ℝ} {A B : Rot} {x y u v w z : E3}

/-- A regular icosahedron centered at x, in pole-and-latitude coordinates.
The two poles are x ± u. The other ten vertices are x ± (B^i) v. -/
structure Icosahedron (X : Set E3) (x u v : E3) (B : Rot) : Prop where
  proper : direct B
  order : orderOf B = 5
  axis : B u = u
  radius : ‖v‖ = ‖u‖
  angle : goldenAngle u v
  poles : x+u ∈ X ∧ x+ -u ∈ X
  rings : ∀ i : ℕ, x+(B^i) v ∈ X ∧ x+ -((B^i) v) ∈ X

def twoWay (X : Set E3) (x y : E3) (t : ℝ) := Best X x y t ∧ edgePair X y x

lemma axial_negative (h : hostile X (opposite x y) A) (o : orderOf A = 5)
    (g : hostile X y B) (k : orderOf B = 5) (nv : y-x ≠ 0)
    (f : A (y-x) = y-x) (e : B (y-x) = y-x)
    (p : x+ -v ∈ X) (q : ‖v-(y-x)‖ ≤ 2) (i : ℕ) :
    x+ -((B^i) v) ∈ X := by
  obtain ⟨j,l⟩ := same_fifth g.direct_ok k nv e f h.direct_ok o i v
  have m : A (opposite x y-x) = opposite x y-x := by rw [opposite_sub,map_neg,f]
  have n : ‖-v-(opposite x y-x)‖ ≤ 2 := by
    rw [opposite_sub,show -v - -(y-x) = -(v-(y-x)) by abel,norm_neg]
    exact q
  have t := axial_plus h m p n j
  rwa [l,← map_neg]

lemma Best.axial_shell (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (h : hostile X x A) (a : A (y-x) ≠ y-x) (g : hostile X y B)
    (f : B (y-x) = y-x) (ne : ¬ edgePair X (opposite x y) x) :
    ∃ v : E3, Icosahedron X x (y-x) v B := by
  have m := b.antipode ht pack cover h a g f
  have s := m.tip ht pack cover
  obtain ⟨C,p⟩ := s.2.1
  have e : C (y-x) = y-x := by
    by_contra n
    apply ne
    refine ⟨m.pair.2.1,b.pair.1,?_,C,p,?_⟩
    · rw [dist_comm]
      exact m.pair.2.2.1
    rw [← neg_sub (opposite x y),opposite_sub,neg_neg]
    exact n
  have en := b.axial_angle ht pack cover h a g f
  obtain ⟨i,_,_,_,_,l,_,_,q⟩ := en
  have o := (b.tip ht pack cover).2.2 B g
  have r := local_power h.1 b.pair.2.1 b.pair.2.2.1 i
  have n := (local_power h.1 m.pair.2.1 m.pair.2.2.1 i).1
  rw [about,opposite_sub,map_neg] at n
  refine ⟨(A^i) (y-x),g.direct_ok,o,f,(A^i).norm_map _,q,
    ⟨by rw [add_sub_cancel];exact b.pair.2.1,m.pair.2.1⟩,fun j => ?_⟩
  exact ⟨axial_plus g f r.1 l j,axial_negative p (s.2.2 C p) g o
    (sub_ne_zero.mpr (dist_pos.mp b.pair.pos)) e f n l j⟩

/-- The obstruction reduces further to mutual motions or an icosahedral shell. -/
theorem Best.alternatives (b : Best X x y t) (ht : 10 ≤ t)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1) :
    twoWay X x y t ∨ twoWay X x (opposite x y) t ∨
    ∃ (v : E3) (B : Rot), Icosahedron X x (y-x) v B := by
  obtain ⟨A,h,a⟩ := b.pair.2.2.2
  obtain ⟨B,g⟩ := (b.tip ht pack cover).2.1
  by_cases n : B (x-y) = x-y
  · have f : B (y-x) = y-x := by rw [← neg_sub x y,map_neg,n]
    by_cases ne : edgePair X (opposite x y) x
    · exact Or.inr (Or.inl ⟨b.antipode ht pack cover h a g f,ne⟩)
    obtain ⟨v,t⟩ := b.axial_shell ht pack cover h a g f ne
    exact Or.inr (Or.inr ⟨v,B,t⟩)
  exact Or.inl ⟨b,b.pair.2.1,b.pair.1,(dist_comm _ _).trans_le b.pair.2.2.1,B,g,n⟩

theorem shell_or_pair (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (ht : 10 ≤ t) (a : E3) (absent : ¬ (kernel X 1 ∩ Metric.closedBall a (2*t+3)).Nonempty) :
    ∃ x y, dist x a ≤ 2*t+1 ∧ Best X x y t ∧ pentagonal X x ∧ pentagonal X y ∧
      (edgePair X y x ∨ ∃ (v : E3) (B : Rot), Icosahedron X x (y-x) v B) := by
  obtain ⟨x,y,b,l⟩ := good_source pack cover ht absent
  rcases b.alternatives ht pack cover with h|h|h
  · exact ⟨x,y,l,b,b.center ht,b.tip ht pack cover,Or.inl h.2⟩
  · exact ⟨x,_,l,h.1,b.center ht,h.1.tip ht pack cover,Or.inl h.2⟩
  exact ⟨x,y,l,b,b.center ht,b.tip ht pack cover,Or.inr h⟩

end
end CrystalSites

#print axioms CrystalSites.short_generator
#print axioms CrystalSites.short_generator2
#print axioms CrystalSites.plane_sq
#print axioms CrystalSites.align
#print axioms CrystalSites.align_bound
#print axioms CrystalSites.cap_gap
#print axioms CrystalSites.Best.axial_min
#print axioms CrystalSites.Best.radial
#print axioms CrystalSites.Best.axial_visible
#print axioms CrystalSites.Best.axial_sphere
#print axioms CrystalSites.icosa_slope
#print axioms CrystalSites.Best.axial_angle
#print axioms CrystalSites.second_is_negative
#print axioms CrystalSites.Best.antipode
#print axioms CrystalSites.same_fifth
#print axioms CrystalSites.Best.axial_shell
#print axioms CrystalSites.Best.alternatives
#print axioms CrystalSites.shell_or_pair
