import OMAStatements.S_ctln_clique_rule_threshold_linear
import Mathlib

noncomputable section
open Matrix Filter Finset Polynomial
open scoped BigOperators Topology
namespace CTLNSublinear
open OMA.S_ctln_clique_rule_threshold_linear

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev cMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}
def cmb (M : Mat n) : cMat n := M.map (algebraMap ℝ ℂ)
def up (M : Mat n) (t : ℝ) : Mat n := fun i j => M i j + t

structure Network (n : ℕ) (c : ℝ) where
  M : Mat n
  S : Finset (Fin n)
  r : ℝ
  t : ℝ
  size : 0 < n
  hasRow : S.Nonempty
  binary : ∀ i j, M i j = 0 ∨ M i j = 1
  diag0 : ∀ i, M i i = 0
  row : ∀ i, i ∈ S ↔ ∃ j, M i j = 1
  col : ∀ i j, M i j = 1 → j ∈ S
  hr : 0 < r
  ht : 0 < t
  ratio : c * n * r * ((n : ℝ)*t + n*r) ≤ (n : ℝ)*t
  stable : ∀ z ∈ spectrum ℂ (cmb (up M t)), -r < z.re

def missing (G : Fin n → Fin n → Prop) : Mat n :=
  open Classical in fun i j => if i = j then 0 else if G j i then 0 else 1

lemma scaled {G : Fin n → Fin n → Prop} {ε δ : ℝ} (h : 0 < ε + δ) :
    A G ε δ = ε • (1 : Mat n) + (ε+δ) • up (missing G) ((1-ε)/(ε+δ)) := by
  classical
  ext i j
  simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply, up, missing]
  split_ifs <;> field_simp <;> ring

lemma move_spec {M : Mat n} {ε δ : ℝ} (hp : 0 < ε+δ)
    (H : ∀ z ∈ spectrum ℂ (cmb (ε • (1 : Mat n) + (ε+δ) • M)), 0 < z.re)
    (z : ℂ) (hz : z ∈ spectrum ℂ (cmb M)) : -(ε/(ε+δ)) < z.re := by
  let u : ℂˣ := Units.mk0 (↑(ε+δ : ℝ)) (by exact_mod_cast hp.ne')
  have h0 : u • z ∈ spectrum ℂ (u • cmb M) :=
    spectrum.smul_mem_smul_iff.mpr hz
  have h1 : (u • z) + ε ∈ spectrum ℂ (algebraMap ℂ (cMat n) ε + (u • cmb M)) :=
    spectrum.add_mem_add_iff.mpr h0
  have e : algebraMap ℂ (cMat n) ε + (u • cmb M) =
      cmb (ε • (1 : Mat n) + (ε+δ) • M) := by
    ext i j
    by_cases h : i = j <;> simp [h, cmb, Algebra.algebraMap_eq_smul_one, Units.smul_def, u, one_apply]
  rw [e] at h1
  have h2 := H _ h1
  simp [Units.smul_def, u] at h2
  rw [← neg_div, div_lt_iff₀ hp]
  nlinarith


lemma get_network {c q : ℝ} (_hc : 0 < c) (hcq : c * (n : ℝ) ≤ q)
    (ex : Exception n q) : Nonempty (Network n c) := by
  classical
  obtain ⟨G, ε, δ, he, hd, hleg, rfl, ⟨i,j,hij,hg⟩, _, ⟨x,hx,heq⟩, hs⟩ := ex
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he1 : ε < 1 := hleg.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hp : 0 < ε+δ := by positivity
  let M := missing G
  let S := univ.filter (fun i => ∃ j, M i j = 1)
  have hS (u : Fin n) : u ∈ S ↔ ∃ v, M u v = 1 := by simp [S]
  have bin (u v : Fin n) : M u v = 0 ∨ M u v = 1 := by
    simp only [M, missing]
    split_ifs <;> simp
  rw [scaled hp] at heq hs
  let t := (1-ε)/(ε+δ)
  let b := 1 - (ε+δ)*t*(∑ u, x u)
  have heq' (u : Fin n) : ε * x u + (ε+δ) * (∑ v, M u v * x v) = b := by
    rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec] at heq
    have w := congrFun heq u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, up,
      add_mul, sum_add_distrib, ← mul_sum] at w
    change ε * x u + (ε * ((∑ v, M u v * x v) + t * ∑ v, x v) + δ * ((∑ v, M u v * x v) + t * ∑ v, x v)) = 1 at w
    dsimp only [b]
    linarith
  refine ⟨⟨M,S,ε/(ε+δ),t,hn,⟨j,(hS j).mpr ⟨i,?_⟩⟩,bin,?_,hS,?_,by positivity,
    div_pos (by linarith) hp,?_,move_spec hp hs⟩⟩
  · simp [M,missing,hij.symm,hg]
  · intro u
    simp [M, missing]
  · intro u v huv
    by_contra h
    have hv : ∀ w, M v w = 0 := fun w => (bin v w).resolve_right
      (fun h1 => h ((hS v).mpr ⟨w,h1⟩))
    have ev := heq' v
    simp only [hv, zero_mul, sum_const_zero, mul_zero, add_zero] at ev
    have hsum : x v ≤ ∑ w, M u w * x w := by
      have z := single_le_sum (f:=fun w => M u w * x w)
        (fun w _ => mul_nonneg ((bin u w).elim (by intro h0; simp [h0])
          (by intro h1; simp [h1])) (hx w).le) (mem_univ v)
      simpa [huv] using z
    nlinarith [heq' u, mul_pos he (hx u), mul_pos hd (hx v),
      mul_le_mul_of_nonneg_left hsum hp.le]
  · change c * n * (ε / (ε + δ)) * (n * ((1-ε)/(ε+δ)) + n * (ε/(ε+δ)))
       ≤ n * ((1-ε)/(ε+δ))
    have h1 : c * n * ε ≤ (ε+δ)*(1-ε) := by
      have h2 := (le_div_iff₀ he).mp hcq
      nlinarith [mul_pos he (sub_pos.mpr he1),mul_pos hd (sub_pos.mpr he1)]
    field_simp
    nlinarith


/-- A positive matrix has a strictly positive eigenvector. Maximize the lower
    Collatz--Wielandt ratio on the image of the simplex. -/
lemma positive_eigenpair (hn : 0 < n) (B : Mat n) (pos : ∀ i j, 0 < B i j) :
    ∃ (l : ℝ) (y : Fin n → ℝ), 0 < l ∧ (∀ i, 0 < y i) ∧ B *ᵥ y = l • y := by
  classical
  let i₀ : Fin n := ⟨0,hn⟩
  let : Nonempty (Fin n) := ⟨i₀⟩
  let S := stdSimplex ℝ (Fin n)
  have hS : S.Nonempty := ⟨_,ite_eq_mem_stdSimplex ℝ i₀⟩
  have image_pos (x : Fin n → ℝ) (hx : x ∈ S) (i : Fin n) : 0 < (B *ᵥ x) i := by
    obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
      by_contra! h
      have h' : (∑ j, x j) ≤ 0 := sum_nonpos fun j _ => h j
      linarith [hx.2]
    exact sum_pos' (fun j _ => mul_nonneg (pos i j).le (hx.1 j))
      ⟨j,mem_univ _,mul_pos (pos i j) hj⟩
  let g := fun (i : Fin n) (x : Fin n → ℝ) => (B *ᵥ B *ᵥ x) i / (B *ᵥ x) i
  let f := fun x => univ.inf' univ_nonempty (fun i => g i x)
  have fc : ContinuousOn f S := by
    apply ContinuousOn.finset_inf'_apply (f := g)
    intro i _
    apply ContinuousOn.div
    · simp only [mulVec, dotProduct]
      fun_prop
    · simp only [mulVec, dotProduct]
      fun_prop
    · exact fun x hx => (image_pos x hx i).ne'
  obtain ⟨x,hx,hmax⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMaxOn hS fc
  let y := B *ᵥ x
  have yp : ∀ i, 0 < y i := image_pos x hx
  let l := f x
  have bot (i : Fin n) : l * y i ≤ (B *ᵥ y) i :=
    (le_div_iff₀ (yp i)).mp (inf'_le (fun j => g j x) (mem_univ i))
  have pos' (i : Fin n) : 0 < (B *ᵥ y) i :=
    sum_pos (fun j _ => mul_pos (pos i j) (yp j)) univ_nonempty
  have lp : 0 < l := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j => g j x)
    change 0 < univ.inf' univ_nonempty (fun j => g j x)
    rw [hi]
    exact div_pos (pos' i) (yp i)
  refine ⟨l,y,lp,yp,?_⟩
  by_contra bad
  have ex : ∃ j, l * y j < (B *ᵥ y) j := by
    by_contra! none
    exact bad (funext fun j => (none j).antisymm (bot j))
  obtain ⟨j,hj⟩ := ex
  let a := (∑ i, y i)⁻¹
  have hsum : 0 < ∑ i, y i := sum_pos (fun i _ => yp i) univ_nonempty
  have ap : 0 < a := inv_pos.mpr hsum
  have ay : a • y ∈ S := by
    refine ⟨fun i => (mul_pos ap (yp i)).le,?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, a, inv_mul_cancel₀ hsum.ne']
  have gain : l < f (a • y) := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun k => g k (a • y))
    change l < univ.inf' univ_nonempty (fun k => g k (a • y))
    rw [hi]
    have hbetter : (B *ᵥ (l • y)) i < (B *ᵥ B *ᵥ y) i :=
      sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (bot k) (pos i k).le)
        ⟨j,mem_univ _,mul_lt_mul_of_pos_left hj (pos i j)⟩
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at hbetter
    simp only [g, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [lt_div_iff₀ (mul_pos ap (pos' i)), mul_left_comm]
    exact mul_lt_mul_of_pos_left hbetter ap
  exact gain.not_ge (hmax ay)


def mass (M : Mat n) : ℝ := ∑ i, ∑ j, M i j

lemma eig_mem (B : Mat n) (l : ℝ) (x : Fin n → ℝ) (i : Fin n) (hi : 0 < x i)
    (e : B *ᵥ x = l • x) : (l : ℂ) ∈ spectrum ℂ (cmb B) := by
  let y : Fin n → ℂ := fun i => x i
  have ye : cmb B *ᵥ y = (l : ℂ) • y := by
    funext j
    have a := congrFun e j
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at a
    simpa [cmb, y, mulVec, dotProduct] using congrArg Complex.ofReal a
  rw [spectrum.mem_iff]
  intro hu
  have h : (algebraMap ℂ (cMat n) (l : ℂ) - cmb B) *ᵥ y =
      (algebraMap ℂ (cMat n) (l : ℂ) - cmb B) *ᵥ (0 : Fin n → ℂ) := by
    rw [mulVec_zero, Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec,
      one_mulVec, ye, sub_self]
  have hh := congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr hu) h) i
  exact hi.ne' (by simpa [y] using hh)

namespace Network
variable {c : ℝ} (g : Network n c)

lemma nn (i j : Fin n) : 0 ≤ g.M i j :=
  (g.binary i j).elim (fun h => h.ge) (by intro h; simp [h])

lemma lower_mass : (g.S.card : ℝ) ≤ mass g.M := by
  calc
    _ = ∑ i ∈ g.S, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ g.S, ∑ j, g.M i j := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨j,hj⟩ := (g.row i).mp hi
      exact hj ▸ single_le_sum (f:=fun v => g.M i v) (fun v _ => g.nn i v) (mem_univ j)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ g.S)
      (fun i _ _ => sum_nonneg fun j _ => g.nn i j)

lemma pf : ∃ l : ℝ, (l : ℂ) ∈ spectrum ℂ (cmb (up g.M g.t)) ∧
    1 ≤ l ∧ g.t * mass g.M ≤ l * (l - n * g.t) := by
  let B := up g.M g.t
  let : Nonempty (Fin n) := ⟨⟨0,g.size⟩⟩
  obtain ⟨l,x,hl,hx,he⟩ := positive_eigenpair g.size B
    (fun i j => add_pos_of_nonneg_of_pos (g.nn i j) g.ht)
  let s := ∑ j, x j
  have hs : 0 < s := sum_pos (fun j _ => hx j) univ_nonempty
  have lin (i : Fin n) : l*x i = (∑ j, g.M i j * x j) + g.t * s := by
    simpa only [B, mulVec, dotProduct, up, add_mul, sum_add_distrib, ← mul_sum,
      Pi.smul_apply, smul_eq_mul, s] using (congrFun he i).symm
  have rownn (i : Fin n) (j : Fin n) : 0 ≤ g.M i j * x j := mul_nonneg (g.nn i j) (hx j).le
  have hsx (i : Fin n) : g.t * s ≤ l*x i := by
    rw [lin]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => rownn i j)
  obtain ⟨i,hi,hmin⟩ := g.S.exists_min_image x g.hasRow
  obtain ⟨j,hj⟩ := (g.row i).mp hi
  refine ⟨l,eig_mem B l x i (hx i) he,?_,?_⟩
  · have lo : x j ≤ ∑ k, g.M i k * x k := by
      simpa [hj] using single_le_sum (f:=fun k => g.M i k * x k)
        (fun k _ => rownn i k) (mem_univ j)
    apply (mul_le_mul_iff_left₀ (hx i)).mp
    rw [one_mul, lin]
    exact (hmin j (g.col i j hj)).trans (lo.trans (le_add_of_nonneg_right (mul_pos g.ht hs).le))
  · have total : (l - n * g.t) * s = ∑ u, ∑ v, g.M u v * x v := by
      have z := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun u _ => lin u)
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at z
      rw [sub_mul, mul_assoc]
      exact sub_eq_of_eq_add z
    apply (mul_le_mul_iff_left₀ hs).mp
    calc
      _ = ∑ u, ∑ v, g.M u v * (g.t * s) := by
        rw [mass, mul_comm g.t, mul_assoc]
        simp only [sum_mul]
      _ ≤ ∑ u, ∑ v, g.M u v * (l*x v) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (hsx v) (g.nn u v)
      _ = _ := by
        rw [mul_assoc, total]
        simp only [mul_sum, mul_left_comm l]
end Network


lemma enumerate_eigs (B : cMat n) :
    ∃ f : Fin n → ℂ, B.charpoly.roots = univ.val.map f := by
  have hlen : B.charpoly.roots.toList.length = n := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  suffices ∀ l : List ℂ, l.length = n → ∃ f : Fin n → ℂ, (l : Multiset ℂ) = univ.val.map f by
    simpa only [Multiset.coe_toList] using this _ hlen
  intro l
  generalize hn : n = m
  rintro rfl
  exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

lemma factor_eval (B : cMat n) (f : Fin n → ℂ)
    (he : B.charpoly.roots = univ.val.map f) (z : ℂ) :
    (1 + z • B).det = ∏ i, (1 + z * f i) := by
  by_cases hz : z = 0
  · simp [hz]
  have eq : 1 + z • B = (-z) • (Matrix.scalar (Fin n) (-z⁻¹) - B) := by
    rw [smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      smul_smul, neg_mul_neg, mul_inv_cancel₀ hz, one_smul, neg_smul, sub_neg_eq_add]
  rw [eq, Matrix.det_smul, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits B.charpoly).eval_eq_prod_roots, B.charpoly_monic.leadingCoeff, one_mul,
    he, Multiset.map_map, ← prod_eq_multiset_prod, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, mul_sub, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hz, sub_neg_eq_add]


/-- Rank-one variation, also over polynomial rings and at singular matrices. -/
lemma pencil {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (t : R) :
    Matrix.det (fun i j => A i j + t) = A.det + t * ∑ i, ∑ j, A.adjugate i j := by
  let B (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
    fun i j => A i j + if i ∈ s then t else 0
  let v : Fin n → R := fun _ => 1
  have hs (s : Finset (Fin n)) :
      (B s).det = A.det + t * ∑ j ∈ s, ∑ i, A.adjugate i j := by
    induction s using Finset.induction_on with
    | empty =>
      have h : B ∅ = A := by ext; simp [B]
      rw [h]; simp
    | @insert k s hk ih =>
      have hb : B (insert k s) = (B s).updateRow k (B s k + t • v) := by
        ext i j
        by_cases hi : i = k
        · subst i; rw [updateRow_self]; simp [B,hk,v]
        · rw [updateRow_ne hi]; simp [B,hi]
      have hu : ((B s).updateRow k v).det = (A.updateRow k v).det := by
        apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i ∈ s then t else 0) k
        · simp [hk]
        · intro i j
          by_cases hi : i = k
          · subst i; simp [hk]
          · rw [updateRow_ne hi, updateRow_ne hi, updateRow_self]
            simp [B,v]
      have ha : (A.updateRow k v).det = ∑ i, A.adjugate i k := by
        rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
        simp [mulVec, dotProduct, v]
      rw [hb, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, hu, ha,
        ih, sum_insert hk]
      ring
  have eq : B univ = fun i j => A i j + t := by ext; simp [B]
  rw [← eq, hs, sum_comm]

def linMat {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R[X] := 1 + (X : R[X]) • M.map (C : R →+* R[X])

def pol {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : R[X] :=
  (linMat M).det

def slope {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : R[X] :=
  X * ∑ i, ∑ j, (linMat M).adjugate i j

lemma eval_pol {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (z : R) :
    (pol M).eval z = (1 + z • M).det := by
  change evalRingHom z (linMat M).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [linMat, Matrix.one_apply, apply_ite (eval z), mul_comm (M i j) z]

lemma pol_up (M : Mat n) (t : ℝ) :
    pol (cmb (up M t)) = pol (cmb M) + C (t : ℂ) * slope (cmb M) := by
  have hu : linMat (cmb (up M t)) =
      fun i j => linMat (cmb M) i j + C (t : ℂ) * X := by
    apply Matrix.ext; intro i j
    simp [linMat, cmb, up]
    ring
  rw [pol,hu,pencil]
  simp only [pol,slope,mul_assoc]


lemma deg_det (A : Matrix (Fin n) (Fin n) ℂ[X]) (s : Finset (Fin n))
    (h : ∀ i j, (A i j).natDegree ≤ if j ∈ s then 1 else 0) :
    A.det.natDegree ≤ s.card := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ =>
    (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have eq : (∑ i : Fin n, if i ∈ s then 1 else 0 : ℕ) = s.card := by
    rw [sum_boole]; simp
  exact (sum_le_sum fun i _ => h (σ i) i).trans_eq eq

namespace Network
variable {c : ℝ} (g : Network n c)

lemma zero_col (i j : Fin n) (hj : j ∉ g.S) : g.M i j = 0 :=
  (g.binary i j).resolve_right fun h => hj (g.col i j h)

lemma zero_row (i j : Fin n) (hi : i ∉ g.S) : g.M i j = 0 :=
  (g.binary i j).resolve_right fun h => hi ((g.row i).mpr ⟨j,h⟩)

lemma lin_deg (i j : Fin n) :
    (linMat (cmb g.M) i j).natDegree ≤ if j ∈ g.S then 1 else 0 := by
  simp only [linMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, cmb]
  apply natDegree_add_le_of_degree_le
  · rw [Matrix.one_apply]; split <;> simp
  by_cases hj : j ∈ g.S
  · rw [if_pos hj]
    exact natDegree_mul_le.trans (by simp)
  · simp [g.zero_col i j hj]

lemma base_deg : (pol (cmb g.M)).natDegree ≤ g.S.card :=
  deg_det _ g.S g.lin_deg

lemma cofactor_deg (i j : Fin n) :
    ((linMat (cmb g.M)).adjugate i j).natDegree ≤ g.S.card := by
  rw [adjugate_apply]
  refine deg_det _ g.S fun u v => ?_
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]; split <;> simp
  exact g.lin_deg u v

lemma deg (t : ℝ) : (pol (cmb (up g.M t))).natDegree ≤ g.S.card + 1 := by
  rw [pol_up]
  refine natDegree_add_le_of_degree_le (g.base_deg.trans (by omega))
    ((natDegree_C_mul_le _ _).trans ?_)
  rw [slope]
  apply natDegree_mul_le.trans
  rw [natDegree_X, add_comm]
  exact Nat.add_le_add_right (natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => g.cofactor_deg i j) 1

end Network

def factors (s : Finset (Fin n)) (f : Fin n → ℂ) : ℂ[X] :=
  ∏ i ∈ s, (1 + C (f i) * X)

lemma factors_eval (s : Finset (Fin n)) (f : Fin n → ℂ) (z : ℂ) :
    (factors s f).eval z = ∏ i ∈ s, (1 + z * f i) := by
  simp [factors, eval_prod, mul_comm z]

lemma factors_degree (s : Finset (Fin n)) (f : Fin n → ℂ)
    (hn : ∀ i ∈ s, f i ≠ 0) : (factors s f).natDegree = s.card := by
  have hd (i : Fin n) (hi : i ∈ s) : (1 + C (f i) * X).natDegree = 1 := by
    simpa [add_comm] using natDegree_linear (b:=1) (hn i hi)
  unfold factors
  rw [natDegree_prod]
  · exact (sum_congr rfl hd).trans (by simp)
  · intro i hi h
    simpa [h] using hd i hi

lemma pol_eigs (B : cMat n) (f : Fin n → ℂ) (he : B.charpoly.roots = univ.val.map f) :
    pol B = factors (univ.filter fun i => f i ≠ 0) f := by
  apply Polynomial.funext
  intro z
  rw [eval_pol,factor_eval B f he,factors_eval]
  symm; apply prod_filter_of_ne; intro i _ h h0; exact h (by rw [h0,mul_zero,add_zero])


namespace Network
variable {c : ℝ} (g : Network n c)
def d : ℝ := n * g.t
def h : ℝ := g.S.card

lemma npos (g : Network n c) : (0 : ℝ) < n := by exact_mod_cast g.size
lemma dpos : 0 < g.d := mul_pos g.npos g.ht
lemma hone : 1 ≤ g.h := by
  dsimp [h]
  exact_mod_cast g.hasRow.card_pos
lemma hpos : 0 < g.h := lt_of_lt_of_le zero_lt_one g.hone
lemma hn : g.h ≤ n := by
  dsimp [h]
  exact_mod_cast (g.S.card_le_univ.trans_eq (Fintype.card_fin n))

/-- Keep the Perron root separate. Multiplicities are recorded by the indices. -/
structure Data where
  f : Fin n → ℂ
  p : Fin n
  s : Finset (Fin n)
  l : ℝ
  pn : p ∉ s
  fp : f p = (l : ℂ)
  lone : 1 ≤ l
  force : g.t * mass g.M ≤ l * (l - g.d)
  nz : ∀ i ∈ s, f i ≠ 0
  st : ∀ i ∈ s, -g.r < (f i).re
  eq : pol (cmb (up g.M g.t)) = factors (insert p s) f
  tr : ∑ i ∈ s, (f i).re = g.d - l
  small : s.card ≤ g.S.card

lemma data : Nonempty g.Data := by
  obtain ⟨l,hl,hl1,hforce⟩ := g.pf
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one hl1)
  let B := cmb (up g.M g.t)
  obtain ⟨f,he⟩ := enumerate_eigs B
  have sp (w : ℂ) : w ∈ spectrum ℂ B ↔ ∃ i, f i = w := by
    rw [mem_spectrum_iff_isRoot_charpoly, ← mem_roots B.charpoly_monic.ne_zero, he,
      Multiset.mem_map]
    simp
  obtain ⟨p,hp⟩ := (sp _).mp hl
  let T := univ.filter fun i => f i ≠ 0
  have hT (i) : i ∈ T ↔ f i ≠ 0 := by simp [T]
  have pm : p ∈ T := (hT p).mpr (hp.symm ▸ hl0)
  have e : pol B = factors T f := pol_eigs _ _ he
  refine ⟨f,p,T.erase p,l,notMem_erase _ _,hp,hl1,hforce,?_,?_,?_,?_,?_⟩
  · exact fun i h => (hT i).mp (mem_of_mem_erase h)
  · exact fun i _ => g.stable _ ((sp _).mpr ⟨i,rfl⟩)
  · rw [insert_erase pm]; exact e
  · have ht : B.trace = (g.d : ℂ) := by
      simp [B,cmb,Matrix.trace,up,g.diag0,d]
    have ha : ∑ i ∈ T, f i = (g.d : ℂ) := by
      rw [← ht, trace_eq_sum_roots_charpoly, he, ← sum_eq_multiset_sum]
      exact sum_filter_of_ne fun i _ h => h
    have hb := congrArg Complex.re ha
    rw [Complex.re_sum, Complex.ofReal_re, ← add_sum_erase _ _ pm, hp, Complex.ofReal_re] at hb
    linarith
  · have hd := g.deg g.t
    change (pol B).natDegree ≤ _ at hd
    rw [e, factors_degree T f (fun i h => (hT i).mp h)] at hd
    rw [card_erase_of_mem pm]
    omega

namespace Data
variable {g} (a : g.Data)
def gap : ℝ := a.l - g.d
lemma lp : 0 < a.l := lt_of_lt_of_le zero_lt_one a.lone
lemma cost : g.t * g.h ≤ a.l * a.gap :=
  (mul_le_mul_of_nonneg_left g.lower_mass g.ht.le).trans a.force
lemma gp : 0 < a.gap :=
  pos_of_mul_pos_right ((mul_pos g.ht g.hpos).trans_le a.cost) a.lp.le

lemma cap : a.gap ≤ a.s.card * g.r := by
  have z := sum_le_sum (s:=a.s) fun i hi => (a.st i hi).le
  rw [sum_const,nsmul_eq_mul,a.tr] at z
  unfold gap
  linarith

lemma cap_h : a.gap ≤ g.h * g.r :=
  a.cap.trans (mul_le_mul_of_nonneg_right (by unfold h; exact_mod_cast a.small) g.hr.le)

lemma balance : a.l ≤ g.d + n * g.r := by
  have z := a.cap_h.trans (mul_le_mul_of_nonneg_right g.hn g.hr.le)
  unfold gap at z
  linarith


end Data

structure Control (c U : ℝ) : Prop where
  two : 2 ≤ U
  prod : 2 ≤ c * U

variable {U : ℝ}
lemma Control.one (b : Control c U) : 1 ≤ U := by linarith [b.two]
lemma Control.upos (b : Control c U) : 0 < U := by linarith [b.two]

lemma budget (b : Control c U) : 2 * (n*g.r) * (g.d + n*g.r) ≤ U * g.d := by
  have hp := g.hr
  have hd := g.dpos
  calc
    _ ≤ c*U * (n*g.r) * (g.d + n*g.r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b.prod (by positivity)) (by positivity)
    _ = U * (c*n*g.r*(g.d+n*g.r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left g.ratio b.upos.le

lemma nr (b : Control c U) : n*g.r ≤ U := by
  apply (mul_le_mul_iff_left₀ g.dpos).mp
  have hd := g.dpos
  have hr := g.hr
  linarith [g.budget b, mul_nonneg (show 0 ≤ n*g.r by positivity) hd.le,
    sq_nonneg (n*g.r)]

namespace Data
variable {g} (a : g.Data)

lemma lbound (b : Control c U) : a.l ≤ U * g.d := by
  have hr := g.hr
  have hz : 2 * (n*g.r) ≤ U * g.d := by
    exact (le_mul_of_one_le_right (by positivity) (a.lone.trans a.balance)).trans (g.budget b)
  linarith [a.balance, mul_le_mul_of_nonneg_right b.two g.dpos.le]

lemma dmin (b : Control c U) (a : g.Data) : 1 ≤ U * g.d :=
  a.lone.trans (a.lbound b)

lemma mass_gap (b : Control c U) : mass g.M ≤ U * n * a.gap := by
  apply (mul_le_mul_iff_right₀ g.ht).mp
  calc
    _ ≤ a.l * a.gap := a.force
    _ ≤ U * g.d * a.gap := mul_le_mul_of_nonneg_right (a.lbound b) a.gp.le
    _ = _ := by unfold d; ring

lemma h_gap (b : Control c U) : g.h ≤ U * n * a.gap :=
  g.lower_mass.trans (a.mass_gap b)

lemma sparse (a : g.Data) (b : Control c U) : mass g.M ≤ U^2 * g.h := by
  have hu := b.upos
  calc
    _ ≤ U * n * a.gap := a.mass_gap b
    _ ≤ U * n * (g.h * g.r) := mul_le_mul_of_nonneg_left a.cap_h (by positivity)
    _ = U * g.h * (n*g.r) := by ring
    _ ≤ U * g.h * U := mul_le_mul_of_nonneg_left (g.nr b) (mul_pos hu g.hpos).le
    _ = _ := by ring

lemma lower_gap (b : Control c U) : g.h * g.r ≤ U^2 * a.gap := by
  calc
    _ ≤ U * n * a.gap * g.r := mul_le_mul_of_nonneg_right (a.h_gap b) g.hr.le
    _ = U * a.gap * (n*g.r) := by ring
    _ ≤ U * a.gap * U := mul_le_mul_of_nonneg_left (g.nr b) (mul_pos b.upos a.gp).le
    _ = _ := by ring

lemma large (b : Control c U) : g.h ≤ U^2 * a.s.card := by
  apply (mul_le_mul_iff_left₀ g.hr).mp
  rw [mul_assoc]
  exact (a.lower_gap b).trans (mul_le_mul_of_nonneg_left a.cap (sq_nonneg _))

lemma abs_h : (∑ i ∈ a.s, |(a.f i).re|) ≤ 2 * g.h * g.r := by
  have hs : (∑ i ∈ a.s, |(a.f i).re|) ≤
      ∑ i ∈ a.s, ((a.f i).re + 2 * g.r) :=
    sum_le_sum fun i hi => abs_le.mpr ⟨by linarith [a.st i hi], by linarith [g.hr]⟩
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, a.tr] at hs
  have hz : (a.s.card : ℝ) ≤ g.h := by unfold h; exact_mod_cast a.small
  have hg := a.gp
  unfold gap at hg
  linarith [mul_le_mul_of_nonneg_right hz g.hr.le]

lemma abs_U (b : Control c U) : (∑ i ∈ a.s, |(a.f i).re|) ≤ 2 * U := by
  have hh := (mul_le_mul_of_nonneg_right g.hn g.hr.le).trans (g.nr b)
  linarith [a.abs_h]

end Data
end Network


lemma disk_bound (p : ℂ[X]) {R B : ℝ} (hb : ∀ w : ℂ, ‖w‖ = R → ‖p.eval w‖ ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ R) : ‖p.eval z‖ ≤ B := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U:=Metric.closedBall (0 : ℂ) R) (f:=fun w => p.eval w)
    Metric.isBounded_closedBall p.differentiable.diffContOnCl
  · exact fun w hw => hb w (by simpa using Metric.frontier_closedBall_subset_sphere hw)
  · exact subset_closure (by simpa using hz)

lemma coeff_bound (p : ℂ[X]) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ B) (j : ℕ) : ‖p.coeff j‖ ≤ B := by
  by_cases hj : j ∈ p.support
  · suffices ‖p.coeff j‖ ^ 2 ≤ B ^ 2 by exact le_of_sq_le_sq this hB
    refine (single_le_sum (f:=fun i => ‖p.coeff i‖ ^ 2)
      (fun i _ => sq_nonneg _) hj).trans ?_
    rw [p.sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle
    · exact (p.continuous.norm.pow 2).continuousOn.circleIntegrable' 
    · intro w hw
      exact pow_le_pow_left₀ (norm_nonneg _) (hb w (by simpa using hw)) _
  · simpa [notMem_support_iff.mp hj] using hB

lemma prod_exp_le {ι : Type} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, a i ≤ Real.exp (∑ i ∈ s, (a i - 1)) := by
  rw [Real.exp_sum]
  exact prod_le_prod ha fun i _ => by linarith [Real.add_one_le_exp (a i - 1)]

def frob (A : cMat n) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

open scoped ComplexOrder in
lemma det_frob (A : cMat n) : ‖A.det‖ ^ 2 ≤ Real.exp (frob A - n) := by
  have ps := Matrix.posSemidef_conjTranspose_mul_self A
  let e := ps.isHermitian.eigenvalues
  have he : ‖A.det‖ ^ 2 = ∏ i, e i := by
    apply Complex.ofReal_injective
    have v := ps.isHermitian.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, mul_comm] at v
    rw [Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_prod]
    exact v
  have sum : frob A = ∑ i, e i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    change _ = ∑ i, (ps.isHermitian.eigenvalues i : ℂ)
    refine Eq.trans ?_ ps.isHermitian.trace_eq_sum_eigenvalues
    unfold frob
    rw [sum_comm]
    simp only [Complex.ofReal_sum, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm]
    rfl
  have le := prod_exp_le univ e fun i _ => ps.eigenvalues_nonneg i
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at le
  rw [he,sum]
  exact le


lemma eval_linMat {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (z : R) :
    (evalRingHom z).mapMatrix (linMat M) = 1 + z • M := by
  ext i j
  simp [linMat, Matrix.one_apply, apply_ite (eval z), mul_comm (M i j) z]

lemma eval_adj {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (z : R)
    (i j : Fin n) : ((linMat M).adjugate i j).eval z = (1 + z • M).adjugate i j := by
  change (evalRingHom z).mapMatrix (linMat M).adjugate i j = _
  rw [RingHom.map_adjugate, eval_linMat]

lemma det_by_rows (M : Mat n) (A : cMat n)
    (h : ∀ i, (∑ j, ‖A i j‖ ^ 2) ≤ 1 + 4 * ∑ j, M i j) :
    ‖A.det‖ ≤ Real.exp (2 * mass M) := by
  have hu : frob A ≤ n + 4 * mass M := by
    have a := sum_le_sum (s:=univ) (fun i _ => h i)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,← mul_sum] at a
    exact a
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _), ← Real.exp_add]
  exact (det_frob A).trans (Real.exp_le_exp.mpr (by linarith))

namespace Network
variable {c U : ℝ} (g : Network n c)

lemma row_norm {z : ℂ} (hz : ‖z‖ ≤ 2) (i : Fin n) :
    (∑ j, ‖(1 + z • cmb g.M) i j‖ ^ 2) ≤ 1 + 4 * ∑ j, g.M i j := by
  have he : (∑ j : Fin n, if i = j then 1 else 0 : ℝ) = 1 := by simp
  rw [← he,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    cmb, Matrix.map_apply]
  by_cases hij : i = j
  · subst j; simp [g.diag0]
  rcases g.binary i j with h | h
  · simp [hij,h]
  · simp [hij,h]; nlinarith [norm_nonneg z]

lemma base_norm {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖(pol (cmb g.M)).eval z‖ ≤ Real.exp (2 * mass g.M) := by
  rw [eval_pol]
  exact det_by_rows g.M _ (g.row_norm hz)

lemma cofactor_norm {z : ℂ} (hz : ‖z‖ ≤ 2) (i j : Fin n) :
    ‖((linMat (cmb g.M)).adjugate i j).eval z‖ ≤ Real.exp (2 * mass g.M) := by
  rw [eval_adj, adjugate_apply]
  apply det_by_rows
  intro k
  by_cases hkj : k = j
  · subst k
    simp only [updateRow_self, Pi.single_apply, apply_ite norm, norm_one, norm_zero,
      ite_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have v := sum_nonneg (s:=univ) fun k _ => g.nn j k
    simpa using (show (1 : ℝ) ≤ 1 + 4 * ∑ k, g.M j k by linarith)
  · simp only [updateRow_ne hkj]
    exact g.row_norm hz k

def residual (i j : Fin n) : ℂ[X] :=
  (linMat (cmb g.M)).adjugate i j - if i = j then pol (cmb g.M) else 0

lemma res_out (i j : Fin n) (hij : i ∉ g.S ∨ j ∉ g.S) : g.residual i j = 0 := by
  unfold residual
  apply sub_eq_zero.mpr
  rcases hij with hi | hj
  · have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ[X] => A i j)
      (mul_adjugate (linMat (cmb g.M)))
    simpa [Matrix.mul_apply,linMat,cmb,fun k => g.zero_row i k hi, Matrix.one_apply,
      ite_mul, mul_ite,pol] using h
  · have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ[X] => A i j)
      (adjugate_mul (linMat (cmb g.M)))
    simpa [Matrix.mul_apply,linMat,cmb,fun k => g.zero_col k j hj, Matrix.one_apply,
      ite_mul,mul_ite,pol] using h


def remPoly : ℂ[X] := ∑ i ∈ g.S, ∑ j ∈ g.S, g.residual i j

lemma slope_id : slope (cmb g.M) =
    X * ((n : ℂ[X]) * pol (cmb g.M) + g.remPoly) := by
  have ext : g.remPoly = ∑ i, ∑ j, g.residual i j := by
    unfold remPoly
    calc
      _ = ∑ i ∈ g.S, ∑ j, g.residual i j := sum_congr rfl fun i _ =>
        sum_subset (subset_univ _) fun j _ hj => g.res_out i j (Or.inr hj)
      _ = _ := sum_subset (subset_univ _) fun i _ hi =>
        sum_eq_zero fun j _ => g.res_out i j (Or.inl hi)
  rw [ext]
  simp [residual,sum_sub_distrib,slope]

lemma rem_norm {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖g.remPoly.eval z‖ ≤ g.h * (g.h * (2 * Real.exp (2 * mass g.M))) := by
  let b := Real.exp (2 * mass g.M)
  have le (i j : Fin n) : ‖(g.residual i j).eval z‖ ≤ 2 * b := by
    rw [residual,eval_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    apply add_le_add (g.cofactor_norm hz i j)
    split
    · exact g.base_norm hz
    · simpa using (Real.exp_pos (2 * mass g.M)).le
  have hu {k : ℝ} (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ ≤ k) :
      ‖∑ i ∈ g.S, f i‖ ≤ g.h * k := by
    refine (norm_sum_le _ _).trans ?_
    simpa [h] using (sum_le_sum (s:=g.S) (fun i _ => hf i))
  simp only [remPoly,eval_finsetSum]
  exact hu _ fun i => hu _ (le i)

def height (U : ℝ) : ℝ := 2 * U^2 + 4

lemma height_pos (U : ℝ) : 0 < height U := by unfold height; positivity

lemma auxiliary (a : g.Data) (b : Control c U) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖(pol (cmb g.M)).eval z‖ ≤ Real.exp (height U * g.h) ∧
    ‖g.remPoly.eval z‖ ≤ Real.exp (height U * g.h) := by
  have hg := g.hone
  have hs := a.sparse b
  constructor
  · exact (g.base_norm hz).trans (Real.exp_le_exp.mpr (by unfold height; linarith))
  refine (g.rem_norm hz).trans ?_
  have hh : g.h ≤ Real.exp g.h := by linarith [Real.add_one_le_exp g.h]
  have ht : 2 ≤ Real.exp (2*g.h) := by linarith [Real.add_one_le_exp (2*g.h)]
  calc
    _ ≤ Real.exp g.h * (Real.exp g.h * (Real.exp (2*g.h) * Real.exp (2 * mass g.M))) := by
      have hp := g.hpos
      gcongr
    _ ≤ _ := by
      simp only [← Real.exp_add, Real.exp_le_exp, height]
      linarith
end Network

lemma eval_cmb (M : Mat n) (x : ℝ) :
    (pol (cmb M)).eval (x : ℂ) = (((1 + x • M).det : ℝ) : ℂ) := by
  rw [eval_pol]
  change _ = Complex.ofRealHom (1 + x • M).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [cmb, Matrix.one_apply, apply_ite Complex.ofReal]

lemma positive_path {f : ℝ → ℝ} (hc : Continuous f) {x : ℝ} (hx : 0 ≤ x)
    (hz : 0 < f 0) (h : ∀ t ∈ Set.Icc 0 x, f t ≠ 0) : 0 < f x := by
  by_contra! he
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hx hc.continuousOn
    (show 0 ∈ Set.Icc (f x) (f 0) from ⟨he,hz.le⟩)
  exact h t ht ht'

namespace Network
variable {c U : ℝ} (g : Network n c)

/-- There is a real zero in the negative unit interval. If the determinant
    stayed positive, the vector adj(I-tM)1 could never first lose positivity.
    At t=1 its smallest coordinate among active rows is impossible. -/
lemma root_exists : ∃ x ∈ Set.Icc (0 : ℝ) 1, (pol (cmb g.M)).eval (-(x : ℂ)) = 0 := by
  let B := fun t : ℝ => 1 + (-t) • g.M
  let y := fun t : ℝ => (B t).adjugate *ᵥ fun _ => (1 : ℝ)
  have dc : Continuous fun t => (B t).det := by
    simp only [B,← eval_pol]
    exact (pol g.M).continuous.comp continuous_neg
  have yc (i : Fin n) : Continuous fun t => y t i := by
    simp only [y,B,mulVec,dotProduct,← eval_adj,mul_one]
    exact continuous_finsetSum _ fun j _ =>
      ((linMat g.M).adjugate i j).continuous.comp continuous_neg
  by_contra! hn
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (B t).det := by
    refine positive_path dc ht.1 (by simp [B]) ?_
    intro u hu h
    apply hn u ⟨hu.1,hu.2.trans ht.2⟩
    rw [← Complex.ofReal_neg, eval_cmb, show (1 + -u • g.M).det = 0 from h,
      Complex.ofReal_zero]
  have hy (t : ℝ) (i : Fin n) :
      y t i - t * (∑ j, g.M i j * y t j) = (B t).det := by
    have e : B t *ᵥ y t = (B t).det • (fun _ => (1 : ℝ)) := by
      unfold y
      rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
    conv_lhs at e => rw [show B t = 1 + -t • g.M from rfl,add_mulVec,one_mulVec,smul_mulVec]
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,mul_one,sub_eq_add_neg,
      mulVec,dotProduct] using congrFun e i
  let : Nonempty (Fin n) := ⟨⟨0,g.size⟩⟩
  let m := fun t => univ.inf' univ_nonempty (y t)
  have mc : Continuous m :=
    Continuous.finset_inf'_apply (f:=fun i t => y t i) univ_nonempty fun i _ => yc i
  have m0 : 0 < m 0 := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (y 0)
    unfold m; rw [hi]; simp [y,B]
  have hb (t) (i) : m t ≤ y t i := inf'_le _ (mem_univ i)
  have mp : 0 < m 1 := by
    refine positive_path mc zero_le_one m0 ?_
    intro t ht hm
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (y t)
    have h0 : y t i = 0 := hi.symm.trans hm
    have hnn := sum_nonneg (s:=univ) fun j _ => mul_nonneg (g.nn i j) (hm ▸ hb t j)
    linarith [hy t i,mul_nonneg ht.1 hnn,hd t ht]
  obtain ⟨i,hi,hmin⟩ := g.S.exists_min_image (y 1) g.hasRow
  obtain ⟨j,hj⟩ := (g.row i).mp hi
  have lo : y 1 j ≤ ∑ k, g.M i k * y 1 k := by
    simpa [hj] using single_le_sum (f:=fun k => g.M i k * y 1 k)
      (fun k _ => mul_nonneg (g.nn i k) (mp.le.trans (hb 1 k))) (mem_univ j)
  linarith [hmin j (g.col i j hj),hy 1 i,hd 1 (Set.right_mem_Icc.mpr zero_le_one)]


end Network

lemma deficit_prod {ι : Type} (s : Finset ι) (A B : ι → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (hs : ∀ i, 1 ≤ A i + B i) :
    1 ≤ (∏ i ∈ s, A i) + ∑ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h0 := prod_nonneg (s:=s) fun j _ => ha j
    have h1 := sum_nonneg (s:=s) fun j _ => hb j
    rcases le_total (A i) 1 with h | h
    · nlinarith [hs i,mul_le_mul_of_nonneg_left ih (ha i)]
    · nlinarith [hb i]

lemma deficit_eval (s : Finset (Fin n)) (f : Fin n → ℂ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ ‖(factors s f).eval (-(x : ℂ))‖ + ∑ i ∈ s, |(f i).re| := by
  rw [factors_eval,norm_prod]
  refine deficit_prod _ _ _ (fun i => norm_nonneg _) (fun i => abs_nonneg _) fun i => ?_
  have h := Complex.re_le_norm (1 + -(x : ℂ) * f i)
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im,neg_zero,zero_mul,sub_zero] at h
  have h' := mul_le_mul_of_nonneg_left (le_abs_self (f i).re) hx.1
  linarith [mul_le_mul_of_nonneg_right hx.2 (abs_nonneg (f i).re)]

namespace Network.Data
variable {c U : ℝ} {g : Network n c} (a : g.Data)

lemma identity (z : ℂ) :
    (1 + z * a.l) * ((factors a.s a.f).eval z - (pol (cmb g.M)).eval z) =
      z * (g.t * g.remPoly.eval z - a.gap * (pol (cmb g.M)).eval z) := by
  have eq := congrArg (Polynomial.eval z) a.eq
  rw [pol_up,g.slope_id,eval_add,eval_mul,eval_C,eval_mul,eval_X,eval_add,eval_mul,
    eval_natCast,factors_eval,prod_insert a.pn,a.fp,← factors_eval] at eq
  rw [mul_sub,← eq, gap,d]
  push_cast
  ring

lemma t_bound : n * g.t ≤ a.l := by
  change g.d ≤ _
  exact sub_nonneg.mp a.gp.le

lemma gap_upper (b : Control c U) : n * a.gap ≤ g.h * U := by
  calc
    _ ≤ n * (g.h*g.r) := mul_le_mul_of_nonneg_left a.cap_h g.npos.le
    _ = g.h * (n*g.r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (g.nr b) g.hpos.le

lemma circle_gap (b : Control c U) (z : ℂ) (hz : ‖z‖ = 2) :
    n * ‖(factors a.s a.f - pol (cmb g.M)).eval z‖ ≤
      2 * (1 + g.h * U) * Real.exp (height U * g.h) := by
  let E := Real.exp (height U * g.h)
  have hl : a.l ≤ ‖1 + z * a.l‖ := by
    have v := norm_sub_norm_le (z * (a.l : ℂ)) (-1 : ℂ)
    rw [sub_neg_eq_add,add_comm,norm_neg,norm_one,norm_mul,hz,Complex.norm_real,
      Real.norm_of_nonneg a.lp.le] at v
    linarith [a.lone]
  obtain ⟨hp,hr⟩ := g.auxiliary a b hz.le
  have ht := (mul_le_mul_of_nonneg_right a.t_bound (norm_nonneg (g.remPoly.eval z))).trans
    (mul_le_mul_of_nonneg_left hr a.lp.le)
  have hg : (n : ℝ) * a.gap ≤ a.l * (g.h * U) :=
    (a.gap_upper b).trans (le_mul_of_one_le_left (mul_pos g.hpos b.upos).le a.lone)
  have hd := (mul_le_mul_of_nonneg_right hg (norm_nonneg ((pol (cmb g.M)).eval z))).trans
    (mul_le_mul_of_nonneg_left hp (mul_pos a.lp (mul_pos g.hpos b.upos)).le)
  apply (mul_le_mul_iff_right₀ a.lp).mp
  rw [eval_sub]
  calc
    _ ≤ ‖1 + z * a.l‖ * (n * ‖(factors a.s a.f).eval z - (pol (cmb g.M)).eval z‖) :=
      mul_le_mul_of_nonneg_right hl (mul_nonneg g.npos.le (norm_nonneg _))
    _ = n * (2 * ‖g.t * g.remPoly.eval z - a.gap * (pol (cmb g.M)).eval z‖) := by
      rw [mul_left_comm, ← norm_mul,a.identity,norm_mul,hz]
    _ ≤ n * (2 * (‖(g.t : ℂ) * g.remPoly.eval z‖ +
        ‖(a.gap : ℂ) * (pol (cmb g.M)).eval z‖)) := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg g.ht.le,Real.norm_of_nonneg a.gp.le]
      linarith


def sizeExp (U : ℝ) : ℝ := height U + U + 4

lemma size_bound (a : g.Data) (b : Control c U) :
    (n : ℝ) ≤ Real.exp (sizeExp U * g.h) := by
  let E := Real.exp (height U * g.h)
  obtain ⟨x,hx,hr⟩ := g.root_exists
  have hsmall : n * ‖(factors a.s a.f).eval (-(x : ℂ))‖ ≤ 2 * (1 + g.h*U) * E := by
    have h : ∀ w : ℂ, ‖w‖ = 2 →
        ‖(factors a.s a.f - pol (cmb g.M)).eval w‖ ≤ 2 * (1 + g.h*U) * E / n := by
      intro w hw
      rw [le_div_iff₀ g.npos,mul_comm]
      exact a.circle_gap b w hw
    have hv := disk_bound _ h (-(x : ℂ))
      (by rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hx.1]; linarith [hx.2])
    rw [eval_sub,hr,sub_zero,le_div_iff₀ g.npos,mul_comm] at hv
    exact hv
  have ht := (deficit_eval a.s a.f hx).trans (add_le_add_right a.abs_h _)
  have hn := mul_le_mul_of_nonneg_left ht g.npos.le
  have hr' := mul_le_mul_of_nonneg_left (g.nr b) g.hpos.le
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg (height_pos U).le g.hpos.le)
  have hU : 0 < g.h*U := mul_pos g.hpos b.upos
  calc
    (n : ℝ) ≤ 4 * (1 + g.h*U) * E := by
      linarith [mul_le_mul_of_nonneg_left he hU.le]
    _ ≤ Real.exp (4*g.h) * Real.exp (g.h*U) * E := by
      have hh : 4 ≤ Real.exp (4*g.h) := by linarith [Real.add_one_le_exp (4*g.h),g.hone]
      have hu : 1 + g.h*U ≤ Real.exp (g.h*U) := by linarith [Real.add_one_le_exp (g.h*U)]
      have he' := (zero_lt_one.trans_le he).le
      gcongr
    _ = _ := by unfold sizeExp E; rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
end Network.Data


def energy (M : Mat n) : ℝ := ∑ i, ∑ j, M i j ^ 2

lemma energy_nn (M : Mat n) : 0 ≤ energy M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma det_energy (M : Mat n) {b : ℝ} (h : energy M ≤ n + 2 * b) :
    |M.det| ≤ Real.exp b := by
  have he : frob (cmb M) = energy M := by
    simp [frob,energy,cmb,Complex.norm_real,Real.norm_eq_abs]
  have hd : ‖(cmb M).det‖ = |M.det| := by
    change ‖(Complex.ofRealHom.mapMatrix M).det‖ = _
    rw [← RingHom.map_det]
    simp
  rw [← hd]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _),← Real.exp_add]
  exact (det_frob (cmb M)).trans (Real.exp_le_exp.mpr (by linarith))

lemma energy_le {M N : Mat n} (hm : ∀ i j, 0 ≤ M i j) (h : ∀ i j, M i j ≤ N i j) :
    energy M ≤ energy N :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (hm i j) (h i j) _

lemma energy_add (M N : Mat n) : energy (M+N) ≤ 2 * (energy M + energy N) := by
  simp only [energy, ← sum_add_distrib,mul_sum,Matrix.add_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [sq_nonneg (M i j - N i j)]

lemma energy_smul (x : ℝ) (M : Mat n) : energy (x • M) = x^2 * energy M := by
  simp only [energy,mul_sum,Matrix.smul_apply,smul_eq_mul,mul_pow]

lemma mult_nn {A B : Mat n} (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (i j : Fin n) : 0 ≤ (A * B) i j :=
  sum_nonneg (s:=univ) fun k _ => mul_nonneg (ha i k) (hb k j)

lemma mult_le {A B C D : Mat n} (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hac : ∀ i j, A i j ≤ C i j) (hbd : ∀ i j, B i j ≤ D i j)
    (i j : Fin n) : (A * B) i j ≤ (C * D) i j :=
  sum_le_sum (s:=univ) fun k _ => mul_le_mul (hac i k) (hbd k j) (hb k j) ((ha i k).trans (hac i k))

/-- Squared Frobenius form of the Schur test. -/
lemma energy_mul {N : Mat n} {K : ℝ} (hK : 0 ≤ K)
    (hn : ∀ i j, 0 ≤ N i j) (hr : ∀ i, ∑ j, N i j ≤ K) (hc : ∀ j, ∑ i, N i j ≤ K)
    (T : Mat n) : energy (N*T) ≤ K^2 * energy T := by
  have row (i j : Fin n) : ((N*T) i j)^2 ≤ K * ∑ k, N i k * T k j ^ 2 := by
    rw [Matrix.mul_apply]
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f:=fun k => N i k) (g:=fun k => N i k * T k j ^ 2)
      (fun k _ => hn i k) (fun k _ => mul_nonneg (hn i k) (sq_nonneg _))
      (fun k _ => by simp only [mul_pow]; exact le_of_eq (by ring))).trans ?_
    exact mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun k _ => mul_nonneg (hn i k) (sq_nonneg _))
  unfold energy
  calc
    _ ≤ ∑ i, ∑ j, K * ∑ k, N i k * T k j ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => row i j
    _ = K * ∑ j, ∑ k, (∑ i, N i k) * T k j ^ 2 := by
      simp only [← mul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      simp only [sum_mul]
    _ ≤ K * ∑ j, ∑ k, K * T k j ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hc k) (sq_nonneg _)) hK
    _ = _ := by simp only [← mul_sum]; rw [sq, mul_assoc, sum_comm]


/-- Multiplying by the two unit triangular factors cancels the low-degree
    part to first order and introduces no change of determinant. -/
lemma precondition {N : Mat n} (hn : ∀ i j, 0 ≤ N i j) (hd : ∀ i, N i i = 0) :
    ∃ P : Mat n, (∀ i j, 0 ≤ P i j) ∧ (∀ i j, P i j ≤ (N * N) i j) ∧
      ∀ x : ℝ, (1 + x • N + x^2 • P).det = 1 := by
  let L : Mat n := Matrix.of fun i j => if j < i then N i j else 0
  let H : Mat n := Matrix.of fun i j => if i < j then N i j else 0
  have hL (i j) : 0 ≤ L i j := by unfold L; rw [Matrix.of_apply]; split <;> simp [hn]
  have hH (i j) : 0 ≤ H i j := by unfold H; rw [Matrix.of_apply]; split <;> simp [hn]
  have aL (i j) : L i j ≤ N i j := by unfold L; rw [Matrix.of_apply]; split <;> simp [hn]
  have aH (i j) : H i j ≤ N i j := by unfold H; rw [Matrix.of_apply]; split <;> simp [hn]
  have hN : N = L+H := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [L,H,h,not_lt.mpr h.le]
    · simp [L,H,h,hd]
    · simp [L,H,h,not_lt.mpr h.le]
  refine ⟨L*H,mult_nn hL hH,mult_le hL hH aL aH,fun x => ?_⟩
  have dl : (1 + x • L).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L]
    · intro i j hij
      change i < j at hij
      simp [L,one_apply,hij.ne,not_lt.mpr hij.le]
  have dh : (1 + x • H).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [H]
    · intro i j hij
      change j < i at hij
      simp [H,one_apply,hij.ne',not_lt.mpr hij.le]
  have he : 1 + x • N + x^2 • (L*H) = (1 + x • L) * (1 + x • H) := by
    rw [hN,smul_add,add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,
      smul_mul_assoc,mul_smul_comm,smul_smul,← sq]
    abel
  rw [he,det_mul,dl,dh,one_mul]

lemma diag_energy (w : Fin n → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    {E : Mat n} (he : ∀ i j, 0 ≤ E i j) {x : ℝ} (hx : 0 ≤ x) :
    energy (diagonal w - x • E) ≤ n + x^2 * energy E := by
  have h (i j) : ((diagonal w - x • E) i j)^2 ≤
      (if i = j then 1 else 0) + x^2 * E i j ^ 2 := by
    rw [Matrix.sub_apply, diagonal_apply,Matrix.smul_apply,smul_eq_mul]
    split
    · have h0 := mul_nonneg (hw i).1 (mul_nonneg hx (he i j))
      nlinarith [(hw i).1,(hw i).2]
    · ring_nf
      exact le_rfl
  have hz := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  simp [energy,sum_add_distrib,← mul_sum] at hz ⊢
  exact hz


lemma energy_step {N T P : Mat n} {K x : ℝ} (hk : 0 ≤ K)
    (hs : x^2*K^2 ≤ 1) (hn : ∀ i j, 0 ≤ N i j) (ht : ∀ i j, N i j ≤ T i j)
    (hr : ∀ i, ∑ j, N i j ≤ K) (hc : ∀ j, ∑ i, N i j ≤ K)
    (hp : ∀ i j, 0 ≤ P i j) (hl : ∀ i j, P i j ≤ (N*N) i j) :
    energy ((T-N) + x • (N*T - P) + x^2 • (P*T)) ≤
      2 * energy (T-N) + 8*x^2*K^2 * energy T := by
  have hT (i j) := (hn i j).trans (ht i j)
  have hP (i j) : P i j ≤ (N*T) i j :=
    (hl i j).trans (mult_le hn hn (fun _ _ => le_rfl) ht i j)
  have h1 : energy (N*T - P) ≤ K^2 * energy T :=
    (energy_le (fun i j => sub_nonneg.mpr (hP i j))
      (fun i j => sub_le_self _ (hp i j))).trans (energy_mul hk hn hr hc T)
  have h2 : energy (P*T) ≤ K^2 * (K^2 * energy T) := by
    refine (energy_le (mult_nn hp hT) (mult_le hp hT hl (fun _ _ => le_rfl))).trans ?_
    rw [Matrix.mul_assoc]
    exact (energy_mul hk hn hr hc _).trans
      (mul_le_mul_of_nonneg_left (energy_mul hk hn hr hc T) (sq_nonneg _))
  rw [add_assoc]
  refine (energy_add _ _).trans ?_
  have h3 := energy_add (x • (N*T-P)) (x^2 • (P*T))
  rw [energy_smul,energy_smul] at h3
  have h4 := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg K)) (energy_nn T))
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (x^2))]

lemma det_step {N T : Mat n} {K x : ℝ} (hk : 0 ≤ K) (hx : 0 ≤ x)
    (hs : x^2*K^2 ≤ 1) (hn : ∀ i j, 0 ≤ N i j) (ht : ∀ i j, N i j ≤ T i j)
    (hd : ∀ i, N i i = 0) (hr : ∀ i, ∑ j, N i j ≤ K) (hc : ∀ j, ∑ i, N i j ≤ K)
    (w : Fin n → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hnw : ∀ j, w j = 1 ∨ ∀ i, N i j = 0) :
    |(diagonal w - x • T).det| ≤
      Real.exp (x^2 * (energy (T-N) + 4*x^2*K^2*energy T)) := by
  obtain ⟨P,hp,hl,hdet⟩ := precondition hn hd
  let E := (T-N) + x • (N*T-P) + x^2 • (P*T)
  have hE (i j) : 0 ≤ E i j := by
    have ha := (hl i j).trans (mult_le hn hn (fun _ _ => le_rfl) ht i j)
    have hb := mult_nn hp (B:=T) (fun i j => (hn i j).trans (ht i j)) i j
    simp only [E,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
    exact add_nonneg (add_nonneg (sub_nonneg.mpr (ht i j)) (mul_nonneg hx (sub_nonneg.mpr ha)))
      (mul_nonneg (sq_nonneg _) hb)
  have nd : N * diagonal w = N := by
    ext i j; rw [mul_diagonal]
    rcases hnw j with h|h
    · rw [h,mul_one]
    · rw [h,zero_mul]
  have pd : P * diagonal w = P := by
    ext i j; rw [mul_diagonal]
    rcases hnw j with h|h
    · rw [h,mul_one]
    · have z : P i j = 0 := le_antisymm ((hl i j).trans_eq
        (by simp [Matrix.mul_apply,h])) (hp i j)
      rw [z, zero_mul]
  have eq : (1 + x • N + x^2 • P) * (diagonal w - x • T) = diagonal w - x • E := by
    unfold E
    simp only [add_mul,mul_sub,one_mul,smul_mul_assoc,mul_smul_comm,nd,pd]
    module
  rw [← one_mul (det _), ← hdet x,← det_mul,eq]
  apply det_energy
  refine (diag_energy w hw hE hx).trans ?_
  have v := energy_step hk hs hn ht hr hc hp hl
  linarith [mul_le_mul_of_nonneg_left v (sq_nonneg x)]


namespace Network
variable {c U : ℝ} (g : Network n c)

def degreeAt (i : Fin n) : ℝ := (∑ j, g.M i j) + ∑ j, g.M j i
def cut (K : ℝ) : Mat n := Matrix.of fun i j =>
  if g.degreeAt i ≤ K ∧ g.degreeAt j ≤ K then g.M i j else 0
def mid (K V : ℝ) (i : Fin n) : ℝ :=
  if K < g.degreeAt i ∧ g.degreeAt i ≤ V then 1 else 0
def band (K V : ℝ) : ℝ := ∑ i, g.mid K V i * g.degreeAt i
def high (V : ℝ) (i : Fin n) : ℝ := if V < g.degreeAt i then g.degreeAt i else 0
def tailMass (V : ℝ) : ℝ := ∑ i, g.high V i

lemma row_pos (i : Fin n) : 0 ≤ ∑ j, g.M i j := sum_nonneg fun j _ => g.nn i j
lemma col_pos (i : Fin n) : 0 ≤ ∑ j, g.M j i := sum_nonneg fun j _ => g.nn j i
lemma deg_pos (i : Fin n) : 0 ≤ g.degreeAt i := add_nonneg (g.row_pos i) (g.col_pos i)
lemma sum_degs : ∑ i, g.degreeAt i = 2 * mass g.M := by
  unfold degreeAt mass
  rw [sum_add_distrib,two_mul]
  congr 1
  rw [sum_comm]
lemma mid_pos (K V : ℝ) (i : Fin n) : 0 ≤ g.mid K V i := by unfold mid; split <;> norm_num
lemma high_pos (V : ℝ) (i : Fin n) : 0 ≤ g.high V i := by
  unfold high; split
  · exact g.deg_pos _
  exact le_rfl

lemma tail_cap (V : ℝ) : g.tailMass V ≤ 2 * mass g.M := by
  rw [← g.sum_degs]
  exact sum_le_sum (s:=univ) fun i _ => by
    unfold high; split
    · exact le_rfl
    exact g.deg_pos _

lemma split_tail {K V : ℝ} (h : K ≤ V) :
    g.tailMass K = g.band K V + g.tailMass V := by
  unfold tailMass band
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold mid high
  rcases lt_or_ge V (g.degreeAt i) with ha|ha
  · simp [ha, h.trans_lt ha, not_le.mpr ha]
  · simp [ha,not_lt.mpr ha,ite_mul]

lemma cut_le (K : ℝ) (i j : Fin n) : g.cut K i j ≤ g.M i j := by
  simp only [cut,Matrix.of_apply]
  split
  · exact le_rfl
  exact g.nn _ _

lemma cut_nn (K : ℝ) (i j : Fin n) : 0 ≤ g.cut K i j := by
  simp only [cut,Matrix.of_apply]
  split
  · exact g.nn _ _
  exact le_rfl

lemma cut_row {K : ℝ} (hK : 0 ≤ K) (i : Fin n) : ∑ j, g.cut K i j ≤ K := by
  by_cases h : g.degreeAt i ≤ K
  · exact (sum_le_sum (s:=univ) fun j _ => g.cut_le K i j).trans
      ((le_add_of_nonneg_right (g.col_pos i)).trans h)
  · simpa [cut,h] using hK
lemma cut_col {K : ℝ} (hK : 0 ≤ K) (j : Fin n) : ∑ i, g.cut K i j ≤ K := by
  by_cases h : g.degreeAt j ≤ K
  · exact (sum_le_sum (s:=univ) fun i _ => g.cut_le K i j).trans
      ((le_add_of_nonneg_left (g.row_pos j)).trans h)
  · simpa [cut,h] using hK

lemma sum_weighted (w : Fin n → ℝ) :
    (∑ i, ∑ j, (w i + w j) * g.M i j) = ∑ i, w i * g.degreeAt i := by
  simp only [degreeAt, mul_add, add_mul, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]


def wt (V a : ℝ) (i : Fin n) : ℝ := Real.exp (-(a * g.high V i))
def shrink (V a v : ℝ) : Mat n :=
  diagonal (g.wt V a) * up g.M v * diagonal (g.wt V a)

lemma wt_low {V a : ℝ} {i} (h : g.degreeAt i ≤ V) : g.wt V a i = 1 := by
  simp [wt,high,not_lt.mpr h]

lemma wtp (V a : ℝ) (i : Fin n) : 0 ≤ g.wt V a i := (Real.exp_pos _).le
lemma wtl (V : ℝ) {a : ℝ} (ha : 0 ≤ a) (i : Fin n) : g.wt V a i ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (g.high_pos V i)))

lemma wt_high {V a e : ℝ} (ha : 0 ≤ a) (he : 0 < e) (hv : 1 ≤ e*a*V)
    {i} (hi : V < g.degreeAt i) : g.wt V a i ≤ e := by
  have q : 1 ≤ e * (a * g.degreeAt i) := by
    rw [← mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left hi.le (mul_nonneg he.le ha))
  unfold wt high
  rw [if_pos hi, Real.exp_neg,inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  have hl := Real.add_one_le_exp (a * g.degreeAt i)
  nlinarith

lemma shrink_entry (V a v : ℝ) (i j : Fin n) :
    g.shrink V a v i j = g.wt V a i * g.wt V a j * (g.M i j + v) := by
  rw [shrink,mul_diagonal,diagonal_mul]
  simp only [up]; ring

lemma cut_shrink {K V : ℝ} (h : K ≤ V) {v : ℝ} (hv : 0 ≤ v) (a : ℝ)
    (i j : Fin n) : g.cut K i j ≤ g.shrink V a v i j := by
  rw [shrink_entry, cut, Matrix.of_apply]
  split
  next z => rw [g.wt_low (z.1.trans h),g.wt_low (z.2.trans h),one_mul,one_mul]
            exact le_add_of_nonneg_right hv
  exact mul_nonneg (mul_nonneg (g.wtp _ _ _) (g.wtp _ _ _)) (add_nonneg (g.nn _ _) hv)

lemma wtprod {V a : ℝ} (ha : 0 ≤ a) (i j : Fin n) :
    g.wt V a i * g.wt V a j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (g.wtp _ _ _) (g.wtp _ _ _),mul_le_one₀ (g.wtl V ha i) (g.wtp _ _ _) (g.wtl V ha j)⟩

lemma shrink_sq {V a v : ℝ} (ha : 0 ≤ a) (i j : Fin n) :
    g.shrink V a v i j ^ 2 ≤
      2 * ((g.wt V a i * g.wt V a j) ^ 2 * g.M i j + v^2) := by
  let w := g.wt V a i * g.wt V a j
  have le : w^2 ≤ 1 := by nlinarith [(g.wtprod (V:=V) ha i j).1,(g.wtprod (V:=V) ha i j).2]
  have h : (g.M i j)^2 = g.M i j := by rcases g.binary i j with f|f <;> simp [f]
  rw [shrink_entry,mul_pow]
  have ht : (g.M i j + v)^2 ≤ 2 * (g.M i j + v^2) := by
    nlinarith [sq_nonneg (g.M i j - v)]
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg w),mul_le_mul_of_nonneg_right le (sq_nonneg v)]

lemma shrink_energy {V a v : ℝ} (ha : 0 ≤ a) :
    energy (g.shrink V a v) ≤ 2 * (mass g.M + (n*v)^2) := by
  have he (i j) : g.shrink V a v i j ^ 2 ≤ 2 * (g.M i j + v^2) := by
    have hp := g.wtprod (V:=V) ha i j
    have h2 : (g.wt V a i * g.wt V a j)^2 ≤ 1 := by nlinarith [hp.1,hp.2]
    linarith [g.shrink_sq (V:=V) (v:=v) ha i j, mul_le_mul_of_nonneg_right h2 (g.nn i j)]
  refine (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => he i j).trans ?_
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mass]
  exact le_of_eq (by ring)


lemma wt_excess {K V a e : ℝ} (ha : 0 ≤ a) (he : 0 < e) (hv : 1 ≤ e*a*V)
    (i j : Fin n) (hi : K < g.degreeAt i) :
    (g.wt V a i * g.wt V a j)^2 ≤ e + (g.mid K V i + g.mid K V j) := by
  have hp := g.wtprod (V:=V) ha i j
  have hsq : (g.wt V a i * g.wt V a j)^2 ≤ g.wt V a i * g.wt V a j := by
    nlinarith [hp.1,hp.2]
  have hj := g.mid_pos K V j
  rcases le_or_gt (g.degreeAt i) V with h|h
  · have hx : g.mid K V i = 1 := by simp [mid,hi,h]
    linarith [hp.2]
  · have hx := g.wt_high ha he hv h
    have h2 := mul_le_of_le_one_right (g.wtp V a i) (g.wtl V ha j)
    linarith [g.mid_pos K V i]

lemma error_entry {K V a e v : ℝ} (hk : K ≤ V) (ha : 0 ≤ a) (he : 0 < e) (hv : 1 ≤ e*a*V)
    (i j : Fin n) :
    ((g.shrink V a v - g.cut K) i j)^2 ≤
      2 * (e*g.M i j + (g.mid K V i + g.mid K V j)*g.M i j + v^2) := by
  simp only [Matrix.sub_apply,cut,Matrix.of_apply]
  split
  next h =>
    rw [shrink_entry,g.wt_low (h.1.trans hk),g.wt_low (h.2.trans hk),one_mul,one_mul,add_sub_cancel_left]
    linarith [mul_nonneg he.le (g.nn i j),mul_nonneg (add_nonneg
      (g.mid_pos K V i) (g.mid_pos K V j)) (g.nn i j),sq_nonneg v]
  next h =>
    have hw : (g.wt V a i * g.wt V a j)^2 ≤ e + (g.mid K V i + g.mid K V j) := by
      by_cases hh : g.degreeAt i ≤ K
      · rw [mul_comm, add_comm (g.mid K V i)]
        exact g.wt_excess ha he hv j i (lt_of_not_ge (fun h' => h ⟨hh,h'⟩))
      exact g.wt_excess ha he hv i j (lt_of_not_ge hh)
    rw [sub_zero]
    linarith [g.shrink_sq (V:=V) (v:=v) ha i j, mul_le_mul_of_nonneg_right hw (g.nn i j)]

lemma error_energy {K V a e v : ℝ} (hk : K ≤ V) (ha : 0 ≤ a) (he : 0 < e) (hv : 1 ≤ e*a*V) :
    energy (g.shrink V a v - g.cut K) ≤ 2 * (e*mass g.M + g.band K V + (n*v)^2) := by
  refine (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ)
    fun j _ => g.error_entry (v:=v) hk ha he hv i j).trans ?_
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    g.sum_weighted,band,mass]
  exact le_of_eq (by ring)

lemma price (V a : ℝ) :
    (diagonal (g.wt V a)).det = Real.exp (-(a * g.tailMass V)) := by
  rw [det_diagonal,tailMass,mul_sum,← sum_neg_distrib,Real.exp_sum]
  rfl

lemma unscale (x V a v : ℝ) :
    |(1 - x • up g.M v).det| =
      Real.exp (2*a*g.tailMass V) *
        |(diagonal (fun i => g.wt V a i * g.wt V a i) - x • g.shrink V a v).det| := by
  let D := diagonal (g.wt V a)
  have eq : diagonal (fun i => g.wt V a i * g.wt V a i) - x • g.shrink V a v =
      D * (1 - x • up g.M v) * D := by
    rw [mul_sub, mul_one,sub_mul, mul_smul_comm,smul_mul_assoc]
    simp only [D,diagonal_mul_diagonal,shrink]
  rw [eq,det_mul,det_mul,abs_mul,abs_mul,show D.det = _ from g.price V a,
      abs_of_pos (Real.exp_pos _)]
  have ex : Real.exp (2*a*g.tailMass V) * Real.exp (-(a*g.tailMass V)) *
      Real.exp (-(a*g.tailMass V)) = 1 := by
    rw [← Real.exp_add,← Real.exp_add,show 2*a*g.tailMass V + -(a*g.tailMass V) +
      -(a*g.tailMass V) = 0 by ring, Real.exp_zero]
  linear_combination -|(1 - x • up g.M v).det| * ex


def rate (U : ℝ) : ℝ := 14*U^2 + 2
lemma rate_pos (U : ℝ) : 0 < rate U := by unfold rate; positivity

lemma det_cut (a : g.Data) (b : Control c U) {K V x e : ℝ} (hk : 0 ≤ K) (hkv : K ≤ V)
    (he : 0 < e) (he1 : e ≤ 1) (hx : 0 ≤ x) (hs : x^2*K^2 ≤ e)
    (hv : 1 ≤ e*(e*x^2)*V) (hb : g.band K V ≤ e*g.h)
    (v : ℝ) (hv0 : 0 ≤ v) (hv1 : n*v ≤ 1) :
    |(1 - x • up g.M v).det| ≤ Real.exp (x^2*(rate U * e * g.h + 10)) := by
  let d' := e*x^2
  have hp : 0 ≤ d' := mul_nonneg he.le (sq_nonneg x)
  let w := fun i => g.wt V d' i * g.wt V d' i
  have hw (i) : w i ∈ Set.Icc (0:ℝ) 1 := g.wtprod hp i i
  have hN (j) : w j = 1 ∨ ∀ i, g.cut K i j = 0 := by
    by_cases hj : g.degreeAt j ≤ K
    · left; simp [w,g.wt_low (hj.trans hkv)]
    · right; intro i; simp [cut,hj]
  have HD := det_step hk hx (hs.trans he1) (g.cut_nn K) (g.cut_shrink hkv hv0 d')
    (fun i => by simp [cut,g.diag0]) (g.cut_row hk) (g.cut_col hk) w hw hN
  rw [g.unscale x V d' v]
  refine (mul_le_mul_of_nonneg_left HD (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : (n*v)^2 ≤ 1 := by
    have hvp := mul_nonneg g.npos.le hv0
    nlinarith
  have hc := a.sparse b
  have hT : energy (g.shrink V d' v) ≤ 2 * (U^2*g.h + 1) := by
    linarith [g.shrink_energy (V:=V) (v:=v) hp]
  have hR : energy (g.shrink V d' v - g.cut K) ≤ 2 * (e*(U^2*g.h) + e*g.h + 1) := by
    linarith [g.error_energy (v:=v) hkv hp he hv,mul_le_mul_of_nonneg_left hc he.le]
  have ht : 4*x^2*K^2*energy (g.shrink V d' v) ≤ 4*e*(2*(U^2*g.h+1)) :=
    mul_le_mul (by linarith) hT (energy_nn _) (by positivity)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hR ht) (sq_nonneg x)
  have hcost := mul_le_mul_of_nonneg_left
    ((g.tail_cap V).trans (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)))
    (show 0 ≤ 2*d' by positivity)
  unfold rate
  unfold d' at *
  linarith [mul_le_mul_of_nonneg_left he1 (sq_nonneg x)]

end Network


namespace Network
variable {c U e K : ℝ}

structure Window {g : Network n c} (a : g.Data) (U e x : ℝ) : Prop where
  xp : 0 < x
  one : x ≤ 1
  tiny : 8 * U * x ≤ 1
  sep : x * (1 + 2*g.d) ≤ 6 * |1 - x*a.l|
  upper : ∀ v : ℝ, 0 ≤ v → n*v ≤ 1 →
    |(1 - x • up g.M v).det| ≤ Real.exp (x^2 * (rate U * e * g.h + 10))

lemma separated {g : Network n c} (a : g.Data) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ x ∈ Set.Icc (w/4) w, x * (1 + 2*g.d) ≤ 6 * |1 - x*a.l| := by
  have hd : g.d ≤ a.l := sub_nonneg.mp a.gp.le
  have h := mul_le_mul_of_nonneg_left hd hw.le
  rcases le_total 2 (w*a.l) with h'|h'
  · exact ⟨w,⟨by linarith,le_rfl⟩,by linarith [neg_le_abs (1-w*a.l)]⟩
  exact ⟨w/4,⟨le_rfl,by linarith⟩,by linarith [le_abs_self (1-w/4*a.l)]⟩

lemma band_step (b : Control c U) (he : 0 < e) (he1 : e ≤ 1) (hk : 0 < K) :
    ∃ V y : ℝ, K ≤ V ∧ 0 < y ∧
      ∀ {m : ℕ} (g : Network m c) (a : g.Data), g.band K V ≤ e*g.h →
        ∃ x, y ≤ x ∧ Window a U e x := by
  have hu := b.upos
  let w := min (min 1 (1/(8*U))) (e/K)
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hwt : w ≤ 1 / (8*U) := (min_le_left _ _).trans (min_le_right _ _)
  have hwk : w ≤ e/K := min_le_right _ _
  let y := w/4
  have hy : 0 < y := by unfold y; positivity
  let V := max K (e*(e*y^2))⁻¹
  have hkv : K ≤ V := le_max_left _ _
  have hv : 1 ≤ e*(e*y^2)*V := (inv_le_iff_one_le_mul₀' (by positivity)).mp (le_max_right _ _)
  refine ⟨V,y,hkv,hy,?_⟩
  intro m g a hband
  obtain ⟨x,⟨hxy,hxw⟩,hsep⟩ := separated a hw hw1
  have hx := hy.trans_le hxy
  have hs : x^2*K^2 ≤ e := by
    rw [← mul_pow]
    have h := (le_div_iff₀ hk).mp (hxw.trans hwk)
    exact (pow_le_pow_left₀ (mul_pos hx hk).le h 2).trans (by nlinarith)
  have ht : 8 * U * x ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (hxw.trans hwt)
  have hv' : 1 ≤ e*(e*x^2)*V := by
    have hp := hk.trans_le hkv
    refine hv.trans ?_
    gcongr
  exact ⟨x,hxy,hx,hxw.trans hw1,ht,hsep,g.det_cut a b hk.le hkv he he1 hx.le hs hv' hband⟩

lemma bands (b : Control c U) (he : 0 < e) (he1 : e ≤ 1) (k : ℕ) (hk : 0 < K) :
    ∃ y : ℝ, 0 < y ∧ ∀ {m : ℕ} (g : Network m c) (a : g.Data),
      g.tailMass K ≤ k*e*g.h → ∃ x, y ≤ x ∧ Window a U e x := by
  induction k generalizing K with
  | zero =>
    obtain ⟨V,y,hV,hy,f⟩ := band_step b he he1 hk
    refine ⟨y,hy,?_⟩
    intro m g a h
    apply f g a
    rw [g.split_tail hV] at h
    have h0 : 0 ≤ g.tailMass V := sum_nonneg (s:=univ) fun i _ => g.high_pos V i
    simp only [Nat.cast_zero,zero_mul] at h
    linarith [mul_pos he g.hpos]
  | succ k ih =>
    obtain ⟨V,y,hV,hy,f⟩ := band_step b he he1 hk
    obtain ⟨z,hz,fb⟩ := ih (K:=V) (hk.trans_le hV)
    refine ⟨min y z,lt_min hy hz,?_⟩
    intro m g a h
    rcases le_or_gt (g.band K V) (e*g.h) with hband | hband
    · obtain ⟨x,hx,hwin⟩ := f g a hband
      exact ⟨x,(min_le_left _ _).trans hx,hwin⟩
    rw [Nat.cast_succ,g.split_tail hV] at h
    obtain ⟨x,hx,hwin⟩ := fb g a (by linarith)
    exact ⟨x,(min_le_right _ _).trans hx,hwin⟩

lemma windows (b : Control c U) (he : 0 < e) (he1 : e ≤ 1) :
    ∃ y : ℝ, 0 < y ∧ ∀ {m : ℕ} (g : Network m c) (a : g.Data),
      ∃ x, y ≤ x ∧ Window a U e x := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*U^2/e)
  obtain ⟨y,hy,f⟩ := bands b he he1 k zero_lt_one
  refine ⟨y,hy,?_⟩
  intro m g a
  apply f g a
  have h := (div_lt_iff₀ he).mp hk
  linarith [g.tail_cap 1,a.sparse b,mul_le_mul_of_nonneg_right h.le g.hpos.le]

end Network


lemma affine_det (M : Mat n) (x t : ℝ) :
    (1 - x • up M t).det = (1 - x • M).det +
      t * (-x * ∑ i, ∑ j, (1 - x • M).adjugate i j) := by
  have h : 1 - x • up M t = fun i j => (1 - x • M) i j + t * (-x) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,up]
    ring
  rw [h, pencil, mul_assoc]

namespace Network
variable {c U e x y : ℝ} {g : Network n c} {a : g.Data}

lemma interpolate (g : Network n c) (x : ℝ) :
    (1 - x • up g.M g.t).det = (1 - x • g.M).det +
      g.d * ((1 - x • up g.M (1/n)).det - (1 - x • g.M).det) := by
  rw [affine_det, affine_det, add_sub_cancel_left,← mul_assoc g.d]
  have eq : g.d * (1/n) = g.t := by
    unfold d
    have h := g.npos
    field_simp
  rw [eq]

lemma Window.full (q : Window a U e x) :
    |(1 - x • up g.M g.t).det| ≤ (1 + 2*g.d) * Real.exp (x^2*(rate U*e*g.h+10)) := by
  have hp := g.npos
  have eq : up g.M 0 = g.M := by ext; simp [up]
  have z := q.upper 0 le_rfl (by simp)
  rw [eq] at z
  have hi := q.upper (1/n) (by positivity) (by rw [one_div,mul_inv_cancel₀ hp.ne'])
  rw [g.interpolate x]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos g.dpos]
  have h := (abs_sub _ _).trans (add_le_add hi z)
  linarith [mul_le_mul_of_nonneg_left h g.dpos.le]

lemma Window.factor (a : g.Data) (x : ℝ) :
    |1-x*a.l| * ‖(factors a.s a.f).eval (-(x : ℂ))‖ = |(1 - x • up g.M g.t).det| := by
  have hf := congrArg (fun p : ℂ[X] => ‖p.eval ((-x : ℝ) : ℂ)‖) a.eq
  rw [eval_cmb,Complex.norm_real,Real.norm_eq_abs,neg_smul,← sub_eq_add_neg,
    factors_eval,prod_insert a.pn,a.fp,← factors_eval,norm_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,neg_mul,← sub_eq_add_neg,Complex.ofReal_neg] at hf
  exact hf.symm

lemma Window.qbound (q : Window a U e x) (hy : 0 < y) (hyx : y ≤ x) :
    ‖(factors a.s a.f).eval (-(x : ℂ))‖ ≤
      Real.exp (6/y + x^2*(rate U*e*g.h+10)) := by
  let Q := ‖(factors a.s a.f).eval (-(x : ℂ))‖
  let D := 1+2*g.d
  let E := Real.exp (x^2*(rate U*e*g.h+10))
  have hd : 0 < D := by have := g.dpos; unfold D; positivity
  have h1 : x * D * Q ≤ 6 * (D * E) := by
    refine (mul_le_mul_of_nonneg_right q.sep (show 0 ≤ Q from norm_nonneg _)).trans ?_
    unfold Q; rw [mul_assoc,Window.factor]
    exact mul_le_mul_of_nonneg_left q.full (by norm_num)
  have h : Q ≤ 6 / y * E := by
    have hz := mul_le_mul_of_nonneg_right hyx (mul_nonneg hd.le (show 0 ≤ Q from norm_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ hy]
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith
  rw [Real.exp_add]
  exact h.trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp (6/y)]) (Real.exp_pos _).le)
end Network


lemma modulus_sq (z : ℂ) (x : ℝ) :
    ‖1 + (x : ℂ)*z‖ ^ 2 = 1 + 2*x*z.re + x^2*‖z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im,
    Complex.mul_im]
  ring

lemma neg_modulus (z : ℂ) (x : ℝ) :
    ‖1 + -(x : ℂ)*z‖^2 = 1 - 2*x*z.re + x^2*‖z‖^2 := by
  rw [← Complex.ofReal_neg,modulus_sq]
  ring

lemma factor_gain (z : ℂ) {x : ℝ} (hx : 0 ≤ x) (hs : 4*x*|z.re| ≤ 1) :
    1 + x^2*‖z‖^2 ≤ Real.exp (4*x*|z.re|) * ‖1 + -(x : ℂ)*z‖^2 := by
  have h0 := mul_le_mul_of_nonneg_left (le_abs_self z.re) hx
  have h : 1/2 ≤ ‖1 + -(x : ℂ)*z‖^2 := by
    rw [neg_modulus]
    linarith [mul_nonneg (sq_nonneg x) (sq_nonneg ‖z‖)]
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*x*|z.re| by positivity)
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*x*|z.re|))
    (sq_nonneg ‖1 + -(x : ℂ)*z‖)
  linarith [neg_modulus z x]

namespace Network
variable {c U e x y : ℝ} {g : Network n c} {a : g.Data}

lemma Window.gain (q : Window a U e x) (b : Control c U) (hy : 0 < y) (hyx : y ≤ x) :
    (∏ i ∈ a.s, (1 + x^2*‖a.f i‖^2)) ≤
      Real.exp ((8*U + 12/y + 20) + 2*x^2*rate U*e*g.h) := by
  have h (i) (hi : i ∈ a.s) : 4*x*|(a.f i).re| ≤ 1 := by
    have hp := (single_le_sum (f:=fun j => |(a.f j).re|) (fun j _ => abs_nonneg _) hi).trans
      (a.abs_U b)
    linarith [q.tiny,mul_le_mul_of_nonneg_left hp q.xp.le]
  have hb := q.qbound hy hyx
  rw [factors_eval,norm_prod] at hb
  refine (Finset.prod_le_prod (fun i _ => by positivity)
    (fun i hi => factor_gain (a.f i) q.xp.le (h i hi))).trans ?_
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum,prod_pow]
  have hv : 4*x*(∑ i ∈ a.s, |(a.f i).re|) ≤ 8*U := by
    linarith [mul_le_mul_of_nonneg_left (a.abs_U b) q.xp.le,
      mul_le_mul_of_nonneg_right q.one b.upos.le]
  have hp := prod_nonneg (s:=a.s) fun i _ => norm_nonneg (1 + -(x : ℂ)*a.f i)
  refine (mul_le_mul (Real.exp_le_exp.mpr hv)
    (pow_le_pow_left₀ hp hb 2) (sq_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [sq (Real.exp _),← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
  have hx := q.xp
  simp only [div_eq_mul_inv]
  nlinarith [q.one]

end Network

lemma envelope_line {Y r x : ℝ} {k : ℕ} (hk : Y^2 ≤ (k:ℝ)*x^2) :
    1 + Y*r ≤ Real.exp 1 * (1 + x^2*r^2)^k := by
  have hz : 0 ≤ x^2*r^2 := by positivity
  calc
    _ ≤ 2 * (1 + Y^2*r^2) := by nlinarith [sq_nonneg (Y*r-1),sq_nonneg (Y*r)]
    _ ≤ Real.exp 1 * (1 + (k:ℝ)*(x^2*r^2)) :=
      mul_le_mul (by linarith [Real.add_one_le_exp 1])
        (by linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg r)])
        (by positivity) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) k) (Real.exp_pos _).le


namespace Network
variable {c U : ℝ}

lemma envelope (b : Control c U) (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m : ℕ} (g : Network m c) (a : g.Data),
      (∏ i ∈ a.s, (1 + Y * ‖a.f i‖)) ≤ Real.exp (B + 2*g.h) := by
  let C' := 2*(Y^2+1)*rate U
  have hu := b.upos
  have hr := rate_pos U
  have hp : 0 < C' := by unfold C'; positivity
  let e := min 1 (C')⁻¹
  have he : 0 < e := by unfold e; positivity
  have hc : C' * e ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
  obtain ⟨y,hy,hw⟩ := windows b he (min_le_left _ _)
  let D := 8*U + 12/y + 20
  have hd : 0 < D := by unfold D; positivity
  refine ⟨(Y^2+1)/y^2 * D,by positivity,?_⟩
  intro m g a
  obtain ⟨x,hx,q⟩ := hw g a
  let k := ⌈Y^2/x^2⌉₊
  have xp := q.xp
  have hk : Y^2 ≤ (k:ℝ) * x^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h1 : (k:ℝ)*x^2 ≤ Y^2 + 1 := by
    have h2 : (k:ℝ) < Y^2/x^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (k:ℝ)-1 < Y^2/x^2 := by linarith
    have h4 := (lt_div_iff₀ (by positivity)).mp h3
    nlinarith [q.one]
  have h2 : (k : ℝ) ≤ (Y^2+1)/y^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hx 2) (Nat.cast_nonneg k)).trans h1
  have h3 : (k : ℝ) * (2*x^2*rate U*e*g.h) ≤ g.h := by
    have t := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ 2*rate U*e by positivity)
    unfold C' at hc
    have u : (k : ℝ)*(2*x^2*rate U*e) ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_right u g.hpos.le]
  refine (Finset.prod_le_prod (fun i _ => by positivity)
    (fun i _ => envelope_line (r:=‖a.f i‖) hk)).trans ?_
  rw [prod_mul_distrib,prod_const,prod_pow,← Real.exp_nat_mul]
  have h4 := pow_le_pow_left₀
    (prod_nonneg (s:=a.s) (fun i _ => by positivity)) (q.gain b hy hx) k
  refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have h5 : (a.s.card : ℝ) ≤ g.h := by unfold h; exact_mod_cast a.small
  have h6 := mul_le_mul_of_nonneg_right h2 hd.le
  unfold D at *
  linarith
end Network


lemma factors_bound (I : Finset (Fin n)) (f : Fin n → ℂ) {Y : ℝ} (hY : 0 ≤ Y) (j : ℕ) :
    ‖(factors I f).coeff j‖ * Y^j ≤ ∏ i ∈ I, (1 + Y*‖f i‖) := by
  have h (w : ℂ) (hw : ‖w‖ = 1) :
      ‖((factors I f).comp (C (Y : ℂ)*X)).eval w‖ ≤ ∏ i ∈ I, (1 + Y*‖f i‖) := by
    rw [eval_comp,eval_mul,eval_C,eval_X,factors_eval,norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hY,hw,mul_one]
  have e := coeff_bound _ (prod_nonneg fun i _ => by positivity) h j
  rwa [comp_C_mul_X_coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hY] at e

namespace Network
variable {c U : ℝ} (g : Network n c)

def poly : ℂ[X] := pol (cmb (up g.M g.t))
def order : ℕ := g.poly.natDegree

lemma first_coeff : g.poly.coeff 1 = (g.d : ℂ) := by
  unfold poly pol linMat
  rw [det_one_add_X_smul]
  simp [coeff_one,coeff_add,coeff_smul,coeff_mul_X_pow',d,cmb,trace,up,g.diag0]

lemma first_norm : ‖g.poly.coeff 1‖ = g.d := by
  rw [g.first_coeff,Complex.norm_real,Real.norm_of_nonneg g.dpos.le]

lemma poly_ne : g.poly ≠ 0 := by
  intro h
  have e := g.first_norm
  rw [h,coeff_zero,norm_zero] at e
  exact g.dpos.ne e

lemma top_pos : 0 < ‖g.poly.coeff g.order‖ :=
  norm_pos_iff.mpr (mt leadingCoeff_eq_zero.mp g.poly_ne)

lemma order_eq (a : g.Data) : g.order = (insert a.p a.s : Finset (Fin n)).card := by
  unfold order poly
  rw [a.eq]
  apply factors_degree
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  · rw [a.fp]
    exact_mod_cast a.lp.ne'
  exact a.nz i h

lemma order_bound : (g.order : ℝ) ≤ 2*g.h := by
  have hd : (g.order : ℝ) ≤ g.h+1 := by
    unfold h order poly
    exact_mod_cast g.deg g.t
  linarith [g.hone]

lemma order_large (a : g.Data) (b : Control c U) : g.h ≤ U^2 * g.order := by
  rw [g.order_eq a,card_insert_of_notMem a.pn,Nat.cast_add,Nat.cast_one]
  linarith [a.large b,sq_nonneg U]

lemma growth (b : Control c U) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m : ℕ} (G : Network m c) (_a : G.Data) (j : ℕ),
      ‖G.poly.coeff j‖ * Y^j ≤ G.d * Real.exp (B + 2*G.h) := by
  obtain ⟨B,hB,h⟩ := envelope b Y hY
  have hu := b.upos
  refine ⟨U*(1+Y)+B,by positivity,?_⟩
  intro m G a j
  rw [poly,a.eq]
  refine (factors_bound _ _ hY j).trans ?_
  rw [prod_insert a.pn,a.fp,Complex.norm_real,Real.norm_of_nonneg a.lp.le,add_assoc,
    Real.exp_add,← mul_assoc]
  apply mul_le_mul _ (h G a) (prod_nonneg fun i _ => by positivity)
    (mul_nonneg G.dpos.le (Real.exp_pos _).le)
  have hl := a.lbound b
  have hd := a.lone
  linarith [mul_le_mul_of_nonneg_left hl hY, mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (U*(1+Y))) G.dpos.le,G.dpos]

lemma high_coeff (b : Control c U) {β A : ℝ} (hb : 0 < β) (hA : 0 < A) :
    ∃ H : ℝ, ∀ {m : ℕ} (G : Network m c) (_a : G.Data), H ≤ G.h →
      ∀ j : ℕ, β*G.h ≤ j → ‖G.poly.coeff j‖ ≤ G.d * Real.exp (-A*G.h) := by
  let L := (A+3)/β
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨B,_,h⟩ := growth b (Real.exp_pos L).le
  refine ⟨B,?_⟩
  intro m G a hB j hj
  have hL : L * β = A + 3 := div_mul_cancel₀ _ hb.ne'
  apply (mul_le_mul_iff_left₀ (pow_pos (Real.exp_pos L) j)).mp
  refine (h G a j).trans ?_
  rw [mul_assoc G.d,← Real.exp_nat_mul,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ G.dpos.le
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hj hl.le,congrArg (· * G.h) hL]

end Network


lemma integral_pol (M : Mat n) (h : ∀ i j, ∃ z : ℤ, M i j = ↑z) (k : ℕ) :
    ∃ z : ℤ, (pol (cmb M)).coeff k = (z : ℂ) := by
  choose H hH using h
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of H
  let ι := Int.castRingHom ℂ
  let φ := Polynomial.mapRingHom ι
  have hφ : φ.mapMatrix (linMat A) = linMat (cmb M) := by
    apply Matrix.ext
    intro i j
    change Polynomial.map ι (linMat A i j) = _
    simp [linMat,Matrix.one_apply,apply_ite (Polynomial.map ι),ι,cmb,A,hH]
  have eq : Polynomial.map ι (pol A) = pol (cmb M) := by
    change φ (linMat A).det = _
    rw [RingHom.map_det,hφ]
    rfl
  refine ⟨(pol A).coeff k,?_⟩
  rw [←eq,coeff_map]
  rfl

lemma int_norm {z : ℤ} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz

namespace Network
variable {c U : ℝ} (g : Network n c)

lemma integer_pencil (k : ℕ) :
    ∃ v w : ℤ, (pol (cmb g.M)).coeff k = (v : ℂ) ∧
      (slope (cmb g.M)).coeff k = (w : ℂ) := by
  have hm (i j) : ∃ z : ℤ, g.M i j = (z : ℝ) := by
    rcases g.binary i j with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  have hu (i j) : ∃ z : ℤ, up g.M 1 i j = (z : ℝ) := by
    obtain ⟨z,hz⟩ := hm i j
    exact ⟨z+1,by simp [up,hz]⟩
  obtain ⟨v,hv⟩ := integral_pol g.M hm k
  obtain ⟨w,hw⟩ := integral_pol (up g.M 1) hu k
  rw [pol_up,Complex.ofReal_one,map_one,one_mul,coeff_add,hv] at hw
  exact ⟨v,w-v,hv,by rw [Int.cast_sub]; exact eq_sub_of_add_eq' hw⟩

def heightAll (U : ℝ) : ℝ := Data.sizeExp U + height U + 1

lemma height_le (b : Control c U) : height U ≤ heightAll U := by
  have h1 := height_pos U
  unfold heightAll Data.sizeExp
  linarith [b.upos]

lemma size_le (U : ℝ) : Data.sizeExp U ≤ heightAll U := by
  unfold heightAll
  linarith [height_pos U]

lemma all_pos (b : Control c U) : 0 < heightAll U := (height_pos U).trans_le (height_le b)

lemma slope_bound (a : g.Data) (b : Control c U) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(slope (cmb g.M)).eval z‖ ≤ Real.exp (heightAll U * g.h) := by
  obtain ⟨hb,hr⟩ := g.auxiliary a b (show ‖z‖ ≤ 2 by linarith)
  rw [g.slope_id,eval_mul,eval_X,norm_mul,hz,one_mul,eval_add,eval_mul,eval_natCast]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  have h : (n:ℝ) + 1 ≤ Real.exp (Data.sizeExp U*g.h) * Real.exp g.h := by
    calc
      _ ≤ (2:ℝ)*n := by exact_mod_cast (show n+1 ≤ 2*n by have := g.size; omega)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul (a.size_bound b) (by linarith [Real.add_one_le_exp g.h,g.hone])
          (by norm_num) (Real.exp_pos _).le
  calc
    _ ≤ (n+1 : ℝ) * Real.exp (height U*g.h) := by
      linarith [mul_le_mul_of_nonneg_left hb g.npos.le]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
      rw [←Real.exp_add,←Real.exp_add]
      unfold heightAll; congr 1; ring

lemma coeff_pair (a : g.Data) (b : Control c U) (j : ℕ) :
    ∃ u v : ℤ, g.poly.coeff j = (u : ℂ) + g.t * (v : ℂ) ∧
      ‖(u : ℂ)‖ ≤ Real.exp (heightAll U*g.h) ∧
      ‖(v : ℂ)‖ ≤ Real.exp (heightAll U*g.h) := by
  obtain ⟨u,v,hu,hv⟩ := g.integer_pencil j
  refine ⟨u,v,?_,?_,?_⟩
  · rw [poly,pol_up,coeff_add,coeff_C_mul,hu,hv]
  · rw [←hu]
    apply coeff_bound _ (Real.exp_pos _).le
    intro z hz
    exact (g.auxiliary a b (show ‖z‖ ≤ 2 by linarith)).1.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (height_le b) g.hpos.le))
  · rw [←hv]
    exact coeff_bound _ (Real.exp_pos _).le (fun z h => g.slope_bound a b h) j
end Network


/-- Short real linear combinations of two bounded integer pairs are
    proportional, even if the parameter is arbitrarily large. -/
lemma pencil_ratio {p q : ℂ} {u v w z : ℤ} {E B t : ℝ}
    (ht : 0 < t) (hu : ‖(u : ℂ)‖ ≤ E) (hv : ‖(v : ℂ)‖ ≤ E)
    (hw : ‖(w : ℂ)‖ ≤ E) (ep : p = (u : ℂ) + t * (v : ℂ))
    (eq : q = (w : ℂ) + t * (z : ℂ))
    (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B) (qn : q ≠ 0) (hs : 2*E*B < t) : ‖p‖ ≤ E * ‖q‖ := by
  have eid : (t : ℂ) * ((↑(u*z-w*v) : ℂ)) = (u : ℂ) * q - (w : ℂ) * p := by
    rw [ep,eq]; push_cast; ring
  have small : t * ‖(↑(u*z-w*v) : ℂ)‖ < t := by
    rw [← Real.norm_of_nonneg ht.le,← Complex.norm_real,← norm_mul,eid]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    have he := (norm_nonneg _).trans hu
    linarith [mul_le_mul hu hq (norm_nonneg _) he,mul_le_mul hw hp (norm_nonneg _) he]
  have hd : u*z-w*v = 0 := by
    by_contra hz
    exact (not_le.mpr small) (le_mul_of_one_le_right ht.le (int_norm hz))
  have hc : (u : ℂ)*z = (w : ℂ)*v := by exact_mod_cast sub_eq_zero.mp hd
  have compare (a b : ℤ) (ha : ‖(a:ℂ)‖ ≤ E) (hb : b ≠ 0)
      (h : (b : ℂ)*p = (a : ℂ)*q) : ‖p‖ ≤ E*‖q‖ := by
    calc
      _ ≤ ‖(b:ℂ)‖ * ‖p‖ := le_mul_of_one_le_left (norm_nonneg _) (int_norm hb)
      _ = ‖(a:ℂ)‖ * ‖q‖ := by rw [←norm_mul,h,norm_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  by_cases hn : w = 0
  · have hz : z ≠ 0 := by intro h; apply qn; simp [eq,h,hn]
    apply compare v z hv hz
    rw [eq,ep]
    linear_combination hc
  apply compare u w hu hn
  rw [eq,ep]
  linear_combination -(t : ℂ) * hc

namespace Network
variable {c U A : ℝ} {g : Network n c}

lemma tiny (a : g.Data) (b : Control c U) (ha : 2*heightAll U + 4 ≤ A) :
    2*Real.exp (heightAll U*g.h) * (g.d * Real.exp (-A*g.h)) < g.t := by
  have hn : (n : ℝ) ≤ Real.exp (heightAll U*g.h) :=
    (a.size_bound b).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (size_le U) g.hpos.le))
  have h2 : 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  calc
    _ = g.t * (2 * Real.exp (heightAll U*g.h) * n * Real.exp (-A*g.h)) := by unfold d; ring
    _ < _ := by
      apply mul_lt_of_lt_one_right g.ht
      have hN := g.npos
      calc
        _ ≤ Real.exp 2 * Real.exp (heightAll U*g.h) *
            Real.exp (heightAll U*g.h) * Real.exp (-A*g.h) := by gcongr
        _ < 1 := by
          simp only [← Real.exp_add,Real.exp_lt_one_iff]
          linarith [mul_le_mul_of_nonneg_right ha g.hpos.le,g.hone]

lemma tail_ratio (a : g.Data) (b : Control c U) (ha : 2*heightAll U + 4 ≤ A)
    {j k : ℕ} (hp : ‖g.poly.coeff j‖ ≤ g.d * Real.exp (-A*g.h))
    (hq : ‖g.poly.coeff k‖ ≤ g.d * Real.exp (-A*g.h))
    (hn : g.poly.coeff k ≠ 0) :
    ‖g.poly.coeff j‖ ≤ Real.exp (heightAll U*g.h) * ‖g.poly.coeff k‖ := by
  obtain ⟨u,v,ep,hu,hv⟩ := g.coeff_pair a b j
  obtain ⟨w,z,eq,hw,_⟩ := g.coeff_pair a b k
  exact pencil_ratio g.ht hu hv hw ep eq hp hq hn (tiny a b ha)
end Network


/-- Two widely separated coefficients of a polynomial reach a common
    maximum in the same rescaling. -/
structure Balanced (P : ℂ[X]) (R Z B : ℝ) : Prop where
  rp : 0 < R
  zp : 0 < Z
  bound : ∀ i ≤ P.natDegree, ‖P.coeff i‖ * (R⁻¹)^i ≤ Z
  left : ∃ i ≤ P.natDegree, (i:ℝ) ≤ B ∧ ‖P.coeff i‖ * (R⁻¹)^i = Z
  right : ∃ i ≤ P.natDegree, ((P.natDegree-i:ℕ):ℝ) ≤ B ∧ ‖P.coeff i‖ * (R⁻¹)^i = Z

lemma balance_ivt (k : ℕ) (p : ℕ → ℝ) {B r : ℝ} (hB : 1 ≤ B) (hk : B < k)
    (hp : 0 < p k) (hr : 0 < r)
    (hend : ∀ i ≤ k, B < i → p i * r^(k-i) ≤ p 1 * r^(k-1)) :
    ∃ R ∈ Set.Ioc (0:ℝ) r, ∃ i ≤ k, ∃ j ≤ k, (i:ℝ) ≤ B ∧ B < j ∧
      p i * R^(k-i) = p j * R^(k-j) ∧
      ∀ l ≤ k, p l * R^(k-l) ≤ p i * R^(k-i) := by
  let s := (range (k+1)).filter fun i : ℕ => (i:ℝ) ≤ B
  let t := (range (k+1)).filter fun i : ℕ => B < (i:ℝ)
  have h1 : 1 ∈ s := mem_filter.mpr
    ⟨mem_range_succ_iff.mpr (by exact_mod_cast hB.trans hk.le), by simpa using hB⟩
  have h2 : k ∈ t := mem_filter.mpr ⟨mem_range_succ_iff.mpr le_rfl,hk⟩
  have hs : s.Nonempty := ⟨1,h1⟩
  have ht : t.Nonempty := ⟨k,h2⟩
  let v := fun (i : ℕ) (x : ℝ) => p i * x^(k-i)
  let F := fun x => s.sup' hs fun i => v i x
  let G := fun x => t.sup' ht fun i => v i x
  have fc : Continuous F := Continuous.finset_sup'_apply (f:=v) hs (by intros; unfold v; fun_prop)
  have gc : Continuous G := Continuous.finset_sup'_apply (f:=v) ht (by intros; unfold v; fun_prop)
  have f0 : F 0 ≤ 0 := by
    apply sup'_le
    intro i hi
    have hlt : i < k := by exact_mod_cast lt_of_le_of_lt (mem_filter.mp hi).2 hk
    simp [v,zero_pow (Nat.sub_pos_of_lt hlt).ne']
  have g0 : 0 < G 0 :=
    lt_of_lt_of_le (by simpa [v] using hp) (le_sup' (fun i => v i 0) h2)
  have gr : G r ≤ F r := by
    apply sup'_le
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    exact (hend i (mem_range_succ_iff.mp hi) hb).trans (le_sup' (fun l => v l r) h1)
  obtain ⟨R,hR,he⟩ := intermediate_value_Icc hr.le (fc.sub gc).continuousOn
    (show 0 ∈ Set.Icc (F 0-G 0) (F r-G r) from ⟨by linarith,by linarith⟩)
  have hf : F R = G R := sub_eq_zero.mp he
  have rp : 0 < R := lt_of_le_of_ne hR.1 (by intro h; rw [←h] at hf; linarith)
  obtain ⟨i,hi,hei⟩ := exists_mem_eq_sup' hs fun l => v l R
  obtain ⟨j,hj,hej⟩ := exists_mem_eq_sup' ht fun l => v l R
  have hid : F R = v i R := hei
  have hjd : G R = v j R := hej
  refine ⟨R,⟨rp,hR.2⟩,i,mem_range_succ_iff.mp (mem_filter.mp hi).1,
    j,mem_range_succ_iff.mp (mem_filter.mp hj).1,(mem_filter.mp hi).2,(mem_filter.mp hj).2,
    hid.symm.trans (hf.trans hjd),?_⟩
  intro l hl
  rcases le_or_gt (l:ℝ) B with h|h
  · exact (le_sup' (fun i => v i R)
      (show l ∈ s from mem_filter.mpr ⟨mem_range_succ_iff.mpr hl,h⟩)).trans_eq hid
  · exact (le_sup' (fun i => v i R)
      (show l ∈ t from mem_filter.mpr ⟨mem_range_succ_iff.mpr hl,h⟩)).trans_eq (hf.symm.trans hid)


lemma balance_of_tail (P : ℂ[X]) {B L C' : ℝ} (hB : 1 ≤ B) (hk : B < P.natDegree)
    (hp : 0 < ‖P.coeff P.natDegree‖) (hL : 0 < L) (hC : C' ≤ B * L)
    (hsmall : ∀ j : ℕ, B < (j:ℝ) →
      ‖P.coeff j‖ ≤ ‖P.coeff 1‖ * Real.exp (-(P.natDegree:ℝ)*L))
    (hratio : ∀ j : ℕ, B < (j:ℝ) →
      ‖P.coeff j‖ ≤ Real.exp C' * ‖P.coeff P.natDegree‖) :
    ∃ R Z, Balanced P R Z B := by
  let r := Real.exp (-L)
  let k := P.natDegree
  let p := fun i => ‖P.coeff i‖
  have hr : 0 < r := Real.exp_pos _
  have h1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he (i : ℕ) (_ : i ≤ k) (hi : B < i) :
      p i * r^(k-i) ≤ p 1 * r^(k-1) := by
    calc
      _ ≤ p i := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le h1)
      _ ≤ p 1 * r^k := by
        unfold r; rw [← Real.exp_nat_mul,mul_neg,← neg_mul]
        exact hsmall i hi
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le h1 (Nat.sub_le k 1))
        (norm_nonneg _)
  obtain ⟨R,⟨hR,hRr⟩,i,hi,j,hj,hbi,hbj,hij,hh⟩ := balance_ivt k p hB hk hp hr he
  have hg : p k ≤ p j * R^(k-j) := by
    simpa only [Nat.sub_self,pow_zero,mul_one,hij] using hh k le_rfl
  have hlt : ((k-j:ℕ):ℝ) ≤ B := by
    have hh' : p k ≤ p k * (Real.exp C' * r^(k-j)) := by
      refine hg.trans ?_
      rw [← mul_assoc,mul_comm (p k)]
      exact mul_le_mul (hratio j hbj) (pow_le_pow_left₀ hR.le hRr _)
        (pow_nonneg hR.le _) (mul_pos (Real.exp_pos _) hp).le
    have h2 : 1 ≤ Real.exp C' * r^(k-j) :=
      (mul_le_mul_iff_right₀ hp).mp (by rw [mul_one]; exact hh')
    unfold r at h2
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff] at h2
    apply (mul_le_mul_iff_left₀ hL).mp
    linarith
  have norm_scale (l : ℕ) (hl : l ≤ k) :
      (p l * (R⁻¹)^l)*R^k = p l * R^(k-l) := by
    conv_lhs => rw [mul_assoc,inv_pow,← Nat.sub_add_cancel hl,pow_add]
    field_simp
  have w (l : ℕ) (hl : l ≤ k) : p l * (R⁻¹)^l ≤ p i * (R⁻¹)^i := by
    apply (mul_le_mul_iff_left₀ (pow_pos hR k)).mp
    rw [norm_scale l hl,norm_scale i hi]
    exact hh l hl
  refine ⟨R,p i * (R⁻¹)^i,hR,?_,w,⟨i,hi,hbi,rfl⟩,j,hj,hlt,?_⟩
  · exact (mul_pos hp (pow_pos (inv_pos.mpr hR) k)).trans_le (w k le_rfl)
  · apply mul_right_cancel₀ (pow_pos hR k).ne'
    change (p j * (R⁻¹)^j)*R^k = _
    rw [norm_scale j hj,norm_scale i hi,hij]

namespace Network
variable {c U β : ℝ}

lemma balance (b : Control c U) (hb : 0 < β) :
    ∃ H : ℝ, ∀ {m : ℕ} (g : Network m c) (_a : g.Data), H ≤ g.h →
      1 ≤ β*g.h → β*g.h < g.order → ∃ R Z, Balanced g.poly R Z (β*g.h) := by
  let W := heightAll U
  let L := (W+1)/β
  let A := 2*L + 2*W + 4
  have hw : 0 < W := all_pos b
  have hl : 0 < L := by unfold L; positivity
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨H,h⟩ := high_coeff b hb ha
  refine ⟨H,?_⟩
  intro m g a hh h1 hk
  have hb' : W*g.h ≤ β*g.h*L := by
    have hem : L * β = W + 1 := div_mul_cancel₀ _ hb.ne'
    linarith [congrArg (·*g.h) hem,g.hpos]
  apply balance_of_tail _ h1 hk g.top_pos hl hb'
  · intro j hj
    rw [g.first_norm]
    refine (h g a hh j hj.le).trans ?_
    apply mul_le_mul_of_nonneg_left _ g.dpos.le
    rw [Real.exp_le_exp]
    change -A*g.h ≤ -(g.order:ℝ)*L
    have hu : 2*L ≤ A := by unfold A; linarith
    linarith [mul_le_mul_of_nonneg_right hu g.hpos.le,
      mul_le_mul_of_nonneg_right g.order_bound hl.le]
  · intro j hj
    have hi : 2*heightAll U+4 ≤ A := by change 2*W+4 ≤ A; unfold A; linarith
    exact tail_ratio a b hi (h g a hh j hj.le) (h g a hh g.order hk.le)
      (norm_pos_iff.mp g.top_pos)
end Network


def weight (z : ℂ) : ℝ := max 1 ‖z‖
def reflD (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else ((starRingEnd ℂ) z)⁻¹

lemma weight_pos (z : ℂ) : 0 < weight z := zero_lt_one.trans_le (le_max_left _ _)

lemma refl_small {z : ℂ} (hz : ‖z‖ ≤ 1) : weight z = 1 ∧ reflD z = z :=
  ⟨max_eq_left hz,if_pos hz⟩

lemma refl_big {z : ℂ} (hz : 1 < ‖z‖) :
    weight z = ‖z‖ ∧ ‖reflD z‖ = ‖z‖⁻¹ ∧ (reflD z).re = z.re * (‖z‖⁻¹)^2 := by
  refine ⟨max_eq_right hz.le,?_,?_⟩
  · rw [reflD,if_neg (not_le.mpr hz),norm_inv,Complex.norm_conj]
  · rw [reflD,if_neg (not_le.mpr hz),Complex.inv_re,Complex.conj_re,
      Complex.normSq_conj,Complex.normSq_eq_norm_sq,div_eq_mul_inv,inv_pow]

lemma refl_le (z : ℂ) : ‖reflD z‖ ≤ 1 := by
  rcases le_or_gt ‖z‖ 1 with h|h
  · rw [(refl_small h).2]; exact h
  · rw [(refl_big h).2.1]; exact inv_le_one_of_one_le₀ h.le

lemma refl_circle (w : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    weight w * ‖1+z*reflD w‖ = ‖1+z*w‖ := by
  rcases le_or_gt ‖w‖ 1 with h|h
  · rw [(refl_small h).1,(refl_small h).2,one_mul]
  have hn : (starRingEnd ℂ) w ≠ 0 :=
    norm_pos_iff.mp (by rw [Complex.norm_conj]; linarith)
  have mz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; simp
  have e : (starRingEnd ℂ) w * (1 + z*reflD w) = z * (starRingEnd ℂ) (1 + z*w) := by
    rw [reflD,if_neg (not_le.mpr h),map_add,map_one,map_mul,mul_add,mul_add,
      ← mul_assoc z,mz]
    field_simp
    ring
  have p := congrArg norm e
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,hz,one_mul] at p
  rw [(refl_big h).1]
  exact p

lemma refl_real {R r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : -r ≤ R*z.re) :
    -r ≤ R*(reflD z).re ∧ R*(reflD z).re - 2*r*(1-‖reflD z‖) ≤ R*z.re := by
  rcases le_or_gt ‖z‖ 1 with h|h
  · rw [(refl_small h).2]
    exact ⟨hz,sub_le_self _ (by have := sub_nonneg.mpr h; positivity)⟩
  obtain ⟨_,hn,he⟩ := refl_big h
  rw [he,hn]
  have hu : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
  have hl : 0 ≤ 1 - (‖z‖⁻¹)^2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
  constructor
  · linarith [mul_nonneg hr hl,mul_le_mul_of_nonneg_right hz (sq_nonneg (‖z‖⁻¹))]
  · linarith [mul_le_mul_of_nonneg_right hz hl,
      mul_nonneg hr (sq_nonneg (1-‖z‖⁻¹))]

lemma refl_pair (z : ℂ) {y : ℝ} (hy : 0 ≤ y) :
    (1+y*‖z‖)*(y+‖z‖) ≤ weight z ^ 2 * Real.exp (2*y-(1-‖reflD z‖)) := by
  have aux (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
      (1+y*t)*(y+t) ≤ Real.exp (2*y-(1-t)) := by
    rw [show 2*y-(1-t) = y+(y+t-1) by ring,Real.exp_add]
    exact mul_le_mul (by nlinarith [Real.add_one_le_exp y])
      (by linarith [Real.add_one_le_exp (y+t-1)]) (by positivity) (Real.exp_pos _).le
  rcases le_or_gt ‖z‖ 1 with h|h
  · rw [(refl_small h).1,(refl_small h).2,one_pow,one_mul]
    exact aux _ (norm_nonneg _) h
  obtain ⟨hw,hn,_⟩ := refl_big h
  have hz : 0 < ‖z‖ := zero_lt_one.trans h
  rw [hw,hn]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (aux _ (inv_pos.mpr hz).le (inv_le_one_of_one_le₀ h.le)) (sq_nonneg _))
  field_simp
  ring


def stretch (R : ℝ) (f : Fin n → ℂ) : Fin n → ℂ := fun i => ((R⁻¹ : ℝ) : ℂ) * f i

lemma stretch_re {R : ℝ} (hR : 0 < R) (f : Fin n → ℂ) (i : Fin n) :
    R * (stretch R f i).re = (f i).re := by
  simp [stretch,Complex.mul_re,hR.ne']

lemma stretch_nz {R : ℝ} (hR : 0 < R) {s : Finset (Fin n)} {f : Fin n → ℂ}
    (hn : ∀ i ∈ s, f i ≠ 0) : ∀ i ∈ s, stretch R f i ≠ 0 :=
  fun i hi => mul_ne_zero (by exact_mod_cast (inv_pos.mpr hR).ne') (hn i hi)

lemma Balanced.stretch_one {R Z B : ℝ} {s : Finset (Fin n)} {f : Fin n → ℂ}
    (h : Balanced (factors s f) R Z B) (hn : ∀ i ∈ s, f i ≠ 0) :
    Balanced (factors s (stretch R f)) 1 Z B := by
  have eq : factors s (stretch R f) = (factors s f).comp (C ((R⁻¹ : ℝ) : ℂ)*X) := by
    apply Polynomial.funext
    intro z
    rw [eval_comp,eval_mul,eval_X,eval_C,factors_eval,factors_eval]
    refine prod_congr rfl fun i _ => ?_
    unfold stretch; ring
  have hd : (factors s (stretch R f)).natDegree = (factors s f).natDegree := by
    rw [factors_degree _ _ hn, factors_degree _ _ (stretch_nz h.rp hn)]
  have he (i : ℕ) : ‖(factors s (stretch R f)).coeff i‖ =
      ‖(factors s f).coeff i‖ * (R⁻¹)^i := by
    rw [eq,comp_C_mul_X_coeff,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr h.rp).le]
  refine ⟨zero_lt_one,h.zp,?_,?_,?_⟩
  · simpa only [hd,he,inv_one,one_pow,mul_one] using h.bound
  · simpa only [hd,he,inv_one,one_pow,mul_one] using h.left
  · simpa only [hd,he,inv_one,one_pow,mul_one] using h.right

def mah (s : Finset (Fin n)) (f : Fin n → ℂ) : ℝ := ∏ i ∈ s, weight (f i)
def loss (s : Finset (Fin n)) (f : Fin n → ℂ) : ℝ := ∑ i ∈ s, (1 - ‖reflD (f i)‖)

lemma mah_pos (s : Finset (Fin n)) (f : Fin n → ℂ) : 0 < mah s f :=
  prod_pos fun _ _ => weight_pos _

lemma loss_nn (s : Finset (Fin n)) (f : Fin n → ℂ) : 0 ≤ loss s f :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (refl_le _)

lemma Balanced.bound_one {P : ℂ[X]} {Z B : ℝ} (h : Balanced P 1 Z B)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖P.eval z‖ ≤ (P.natDegree + 1 : ℝ) * Z := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have hi (i) (hi : i ∈ range (P.natDegree+1)) : ‖P.coeff i * z^i‖ ≤ Z := by
    simpa [norm_mul,norm_pow,hz] using h.bound i (mem_range_succ_iff.mp hi)
  simpa using (sum_le_card_nsmul _ _ _ hi)

lemma refl_disk {s : Finset (Fin n)} {f : Fin n → ℂ} {Z B : ℝ}
    (h : Balanced (factors s f) 1 Z B) (hd : (factors s f).natDegree = s.card)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    mah s f * ‖(factors s (reflD ∘ f)).eval z‖ ≤ (s.card + 1 : ℝ) * Z := by
  rw [mul_comm,← le_div_iff₀ (mah_pos s f)]
  refine disk_bound _ (fun w hw => ?_) z hz
  rw [le_div_iff₀ (mah_pos s f),mul_comm]
  have hu := h.bound_one hw
  rw [hd, factors_eval,norm_prod] at hu
  rw [factors_eval,norm_prod,mah,← prod_mul_distrib]
  exact (prod_congr rfl (fun i _ => refl_circle (f i) hw)).le.trans hu


lemma endpoint_inv {y H T Z : ℝ} {k : ℕ} (hy : 0 < y) (hZ : 0 < Z)
    (hk : (k:ℝ) ≤ y^2*H) (h : Z*y^k ≤ T) :
    Z ≤ Real.exp (y*H) * T := by
  have hp := pow_pos hy k
  have ht : 0 ≤ T := ((mul_pos hZ hp).trans_le h).le
  have hb : y⁻¹ ≤ Real.exp (y⁻¹) := by linarith [Real.add_one_le_exp y⁻¹]
  have ha : (k:ℝ) * y⁻¹ ≤ y*H := by
    rw [← div_eq_mul_inv,div_le_iff₀ hy]
    linarith
  calc
    _ = (y⁻¹)^k * (Z*y^k) := by rw [inv_pow]; field_simp
    _ ≤ Real.exp (y⁻¹)^k * T :=
      mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hy).le hb _) h (mul_pos hZ hp).le (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) ht

lemma endpoints {s : Finset (Fin n)} {f : Fin n → ℂ} {y H Z : ℝ}
    (hy : 0 < y) (h : Balanced (factors s f) 1 Z (y^2*H))
    (hd : (factors s f).natDegree = s.card) :
    Z ≤ Real.exp (y*H) * (∏ i ∈ s, (1 + y*‖f i‖)) ∧
    Z ≤ Real.exp (y*H) * (∏ i ∈ s, (y + ‖f i‖)) := by
  obtain ⟨i,_,hi,hei⟩ := h.left
  obtain ⟨j,hj,hj',hej⟩ := h.right
  rw [hd] at hj hj'
  simp only [inv_one,one_pow,mul_one] at hei hej
  constructor
  · apply endpoint_inv hy h.zp hi
    rw [← hei]; exact factors_bound s f hy.le i
  · apply endpoint_inv hy h.zp hj'
    have hq := mul_le_mul_of_nonneg_left (factors_bound s f (inv_pos.mpr hy).le j)
      (pow_pos hy s.card).le
    calc
      _ = y^s.card * (‖(factors s f).coeff j‖ * (y⁻¹)^j) := by
        rw [hej,inv_pow]
        conv_rhs => rw [← Nat.sub_add_cancel hj,pow_add]
        field_simp
      _ ≤ _ := hq
      _ = _ := by
        rw [← prod_const, ← prod_mul_distrib]
        exact prod_congr rfl fun k _ => by field_simp

lemma reflect_loss {s : Finset (Fin n)} {f : Fin n → ℂ} {y H Z : ℝ}
    (hy : 0 < y) (h : Balanced (factors s f) 1 Z (y^2*H))
    (hd : (factors s f).natDegree = s.card) (hk : (s.card:ℝ) ≤ 2*H) :
    Z^2 ≤ mah s f ^ 2 * Real.exp (6*y*H - loss s f) := by
  obtain ⟨hl,hr⟩ := endpoints hy h hd
  have hprod := mul_le_mul hl hr h.zp.le (h.zp.le.trans hl)
  rw [mul_mul_mul_comm,← prod_mul_distrib,← Real.exp_add] at hprod
  have hp := Finset.prod_le_prod (s:=s) (fun i _ => by positivity)
    (fun i _ => refl_pair (f i) hy.le)
  conv_rhs at hp => rw [prod_mul_distrib,prod_pow,← Real.exp_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [sq Z]
  refine hprod.trans ((mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans ?_)
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by unfold loss; linarith [mul_le_mul_of_nonneg_left hk hy.le])) (sq_nonneg _)

lemma reflection {s : Finset (Fin n)} {f : Fin n → ℂ} {y H Z : ℝ}
    (hy : 0 < y) (h : Balanced (factors s f) 1 Z (y^2*H))
    (hd : (factors s f).natDegree = s.card) (hk : (s.card:ℝ) ≤ 2*H)
    (hs : (s.card:ℝ) + 1 ≤ Real.exp (y*H)) :
    loss s f ≤ 8*y*H ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(factors s (reflD ∘ f)).eval z‖ ≤ Real.exp (4*y*H) := by
  have hu (z : ℂ) (hz : ‖z‖ ≤ 1) :=
    (refl_disk h hd hz).trans (mul_le_mul_of_nonneg_right hs h.zp.le)
  have hv : mah s f ≤ Real.exp (y*H) * Z := by
    simpa [factors_eval] using hu 0 (by simp)
  have he := reflect_loss hy h hd hk
  have hm := mah_pos s f
  constructor
  · have h1 := he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hv 2)
      (Real.exp_pos _).le)
    rw [mul_pow,sq (Real.exp _),←Real.exp_add,mul_comm _ (Z^2),mul_assoc,← Real.exp_add] at h1
    have h2 := (le_mul_iff_one_le_right (pow_pos h.zp 2)).mp h1
    rw [Real.one_le_exp_iff] at h2
    linarith
  have hZ : Z ≤ mah s f * Real.exp (3*y*H) := by
    refine le_of_sq_le_sq (he.trans ?_) (mul_pos hm (Real.exp_pos _)).le
    rw [mul_pow,sq (Real.exp _),←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [loss_nn s f])) (sq_nonneg _)
  intro z hz
  apply (mul_le_mul_iff_right₀ hm).mp
  refine (hu z hz).trans ((mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm,←Real.exp_add,show y*H + 3*y*H = 4*y*H by ring]


lemma exp_below {z t : ℝ} (ht : 0 ≤ t) (h : 1 ≤ (1-z)*t) : Real.exp z ≤ t := by
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (-z))).mp
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-z)]) ht)

lemma first_test (v : ℂ) (hv : ‖v‖ ≤ 1) (h : -(1/8) ≤ v.re) :
    Real.exp (1/4 - 2*(1-‖v‖)) ≤ ‖1 + (1:ℂ)*v‖^2 := by
  apply exp_below (sq_nonneg _)
  have ht : ‖1 + (1:ℂ)*v‖^2 = 1 + 2*v.re + ‖v‖^2 := by
    simpa using modulus_sq v 1
  have hl : 3/4 ≤ ‖1 + (1:ℂ)*v‖^2 := by linarith [sq_nonneg ‖v‖]
  have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hv)
  linarith [sq_nonneg (1-‖v‖)]

lemma second_test (v : ℂ) (hv : ‖v‖ ≤ 1) {u : ℝ} (hu : 0 < u) (h : u ≤ 1/2) :
    Real.exp (-(u*v.re) - 2*u^2) ≤ ‖1 + -(u:ℂ)*v‖ := by
  apply exp_below (norm_nonneg _)
  have he' : |u*v.re| ≤ u := by
    rw [abs_mul,abs_of_pos hu]
    exact mul_le_of_le_one_right hu.le ((Complex.abs_re_le_norm v).trans hv)
  have ha := abs_le.mp he'
  have hq : 1-u*v.re ≤ ‖1 + -(u:ℂ)*v‖ := by
    simpa [Complex.mul_re,sub_eq_add_neg] using Complex.re_le_norm (1 + -(u:ℂ)*v)
  have hsq : (u*v.re)^2 ≤ u^2 := by nlinarith [ha.1,ha.2]
  have hl : 1/2 ≤ 1-u*v.re := by linarith [ha.2]
  have hp : 0 ≤ 1 - (-(u*v.re) - 2*u^2) := by nlinarith [ha.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hp)
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg u)]

lemma forbid_right {s : Finset (Fin n)} {f : Fin n → ℂ} {y H : ℝ}
    (hd : loss s f ≤ 8*y*H) (hi : 96*y*H < s.card)
    (hp : ‖(factors s (reflD ∘ f)).eval 1‖ ≤ Real.exp (4*y*H))
    (hr : ∀ i ∈ s, -(1/8) ≤ (reflD (f i)).re) : False := by
  have ht := Finset.prod_le_prod (s:=s) (fun i _ => (Real.exp_pos _).le)
    (fun i hi => first_test _ (refl_le (f i)) (hr i hi))
  rw [←Real.exp_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,prod_pow] at ht
  rw [factors_eval,norm_prod] at hp
  have hu := ht.trans (pow_le_pow_left₀ (prod_nonneg (fun _ _ => norm_nonneg _)) hp 2)
  rw [sq (Real.exp _),← Real.exp_add, Real.exp_le_exp] at hu
  unfold loss at hd
  linarith

lemma real_lower {s : Finset (Fin n)} {f : Fin n → ℂ} {u H : ℝ}
    (hu : 0 < u) (h : u ≤ 1/2) (hk : (s.card:ℝ) ≤ 2*H)
    (hp : ‖(factors s (reflD ∘ f)).eval (-(u:ℂ))‖ ≤ Real.exp (4*u^2*H)) :
    -(8*u*H) ≤ ∑ i ∈ s, (reflD (f i)).re := by
  have ht := Finset.prod_le_prod (s:=s) (fun i _ => (Real.exp_pos _).le)
    (fun i _ => second_test _ (refl_le (f i)) hu h)
  rw [←Real.exp_sum,sum_sub_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul,← mul_sum] at ht
  rw [factors_eval,norm_prod] at hp
  have he := Real.exp_le_exp.mp (ht.trans hp)
  apply (mul_le_mul_iff_left₀ hu).mp
  linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg u)]


namespace Network.Data
variable {c U u R Z : ℝ} {g : Network n c} (a : g.Data)

lemma all_nz : ∀ i ∈ insert a.p a.s, a.f i ≠ 0 := by
  intro i hi
  rcases mem_insert.mp hi with h | h
  · rw [h,a.fp]; exact_mod_cast a.lp.ne'
  exact a.nz i h

lemma full_stable : ∀ i ∈ insert a.p a.s, -g.r ≤ (a.f i).re := by
  intro i hi
  rcases mem_insert.mp hi with h | h
  · rw [h,a.fp,Complex.ofReal_re]; linarith [g.hr,a.lone]
  exact (a.st i h).le

lemma gap_test (hu : 0 < u) (hu' : u ≤ 1/2) (huH : 1 ≤ u*g.h)
    (hi : 96*u^2*g.h < g.order) (hs : (g.order:ℝ) + 1 ≤ Real.exp (u^2*g.h))
    (h : Balanced g.poly R Z ((u^2)^2*g.h)) :
    a.gap ≤ 88*u*g.h*g.r := by
  let s := insert a.p a.s
  let w := stretch R a.f
  let v := reflD ∘ w
  have hr := h.rp
  have hb : Balanced (factors s a.f) R Z ((u^2)^2*g.h) := by
    rw [poly,a.eq] at h; exact h
  have hd : (factors s w).natDegree = s.card := factors_degree _ _ (stretch_nz hr a.all_nz)
  have hk : (s.card:ℝ) ≤ 2*g.h := by rw [← g.order_eq a]; exact g.order_bound
  have hs' : (s.card:ℝ) + 1 ≤ Real.exp (u^2*g.h) := by rw [← g.order_eq a]; exact hs
  obtain ⟨hl,ht⟩ := reflection (pow_pos hu 2) (hb.stretch_one a.all_nz) hd hk hs'
  have hreal (i) (hi' : i ∈ s) :
      -g.r ≤ R*(v i).re ∧ R*(v i).re - 2*g.r*(1-‖v i‖) ≤ (a.f i).re := by
    have hz : -g.r ≤ R*(w i).re := (stretch_re hr a.f i).symm ▸ a.full_stable i hi'
    have hh := refl_real g.hr.le hz
    rw [show R*(w i).re = (a.f i).re from stretch_re hr a.f i] at hh
    exact hh
  have hR : R ≤ 8*g.r := by
    by_contra! hbig
    have h0 : 96*u^2*g.h < s.card := by rw [← g.order_eq a]; exact hi
    refine forbid_right hl h0 (ht 1 (by simp)) ?_
    intro i hi'
    change -(1/8) ≤ (v i).re
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith [(hreal i hi').1]
  have hz : ‖-(u:ℂ)‖ ≤ 1 := by rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hu.le]; linarith
  have hv : -(8*u*g.h) ≤ ∑ i ∈ s, (v i).re :=
    real_lower hu hu' hk (ht _ hz)
  have hh : -(8*u*g.h) - 1 ≤ ∑ i ∈ a.s, (v i).re := by
    unfold s at hv
    rw [sum_insert a.pn] at hv
    have h1 : (v a.p).re ≤ 1 := (Complex.re_le_norm _).trans (refl_le _)
    linarith
  have hd' : ∑ i ∈ a.s, (1-‖v i‖) ≤ 8*u^2*g.h := by
    refine le_trans ?_ hl
    apply sum_le_sum_of_subset_of_nonneg (subset_insert _ _)
    intro i _ _
    exact sub_nonneg.mpr (refl_le _)
  have hm := sum_le_sum (s:=a.s) fun i hi' =>
    (hreal i (mem_insert_of_mem hi')).2
  rw [sum_sub_distrib,← mul_sum,← mul_sum,a.tr] at hm
  have hx : a.gap ≤ R*(8*u*g.h+1) + 2*g.r*(8*u^2*g.h) := by
    unfold gap
    linarith [mul_le_mul_of_nonneg_left hh hr.le,
      mul_le_mul_of_nonneg_left hd' (mul_pos (by norm_num : (0:ℝ) < 2) g.hr).le]
  have h1 : u^2 ≤ u := by nlinarith
  have hp := g.hpos
  have hp' := g.hr
  exact hx.trans (by linarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ 8*u*g.h+1 by positivity),
    mul_le_mul_of_nonneg_right huH hp'.le,
    mul_le_mul_of_nonneg_right h1 (mul_pos hp hp').le])
end Network.Data


namespace Network

lemma order_exponential {H y K : ℝ} (hH : 1 ≤ H) (hk : K ≤ 2*H)
    (hy : 0 < y) (hb : 12 ≤ y^2*H) : K+1 ≤ Real.exp (y*H) := by
  have hh : 0 < H := zero_lt_one.trans_le hH
  have hz : 0 ≤ y*H/2 := by positivity
  have hv : y*H/2 ≤ Real.exp (y*H/2) := by linarith [Real.add_one_le_exp (y*H/2)]
  have hs := pow_le_pow_left₀ hz hv 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at hs
  linarith [mul_le_mul_of_nonneg_right hb hh.le]

lemma no_balance {n : ℕ} {c U u : ℝ} {g : Network n c} (a : g.Data)
    (b : Control c U) (hu : 0 < u) (hu' : u ≤ 1/2) (he : 128*U^2*u = 1)
    (hh : 12 ≤ (u^2)^2*g.h) (hi : 96*u^2*g.h < g.order)
    (ex : ∃ R Z, Balanced g.poly R Z ((u^2)^2*g.h)) : False := by
  obtain ⟨R,Z,hz⟩ := ex
  have ho := order_exponential g.hone g.order_bound (pow_pos hu 2) hh
  have hv : (u^2)^2 ≤ u := by
    have h1 : u^2 ≤ u := by nlinarith
    nlinarith
  have h1 : 1 ≤ u*g.h := by linarith [mul_le_mul_of_nonneg_right hv g.hpos.le]
  have h2 := a.gap_test hu hu' h1 hi ho hz
  have h3 := (a.lower_gap b).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg U))
  have hm := congrArg (· * (g.h*g.r)) he
  linarith [mul_pos g.hpos g.hr]

lemma cutoff {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Network n c → False := by
  let U := max 2 (2/c)
  have b : Control c U := by
    refine ⟨le_max_left _ _,?_⟩
    rw [mul_comm,←div_le_iff₀ hc]
    exact le_max_right _ _
  have hp := b.upos
  let u := (128*U^2)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have he : 128*U^2*u = 1 := mul_inv_cancel₀ (by positivity)
  have hu' : u ≤ 1/2 := by
    unfold u
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    nlinarith [b.two]
  have hβ : 0 < (u^2)^2 := by positivity
  obtain ⟨H,h⟩ := balance b hβ
  let D := max H (12/(u^2)^2)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (Data.sizeExp U*D))
  refine ⟨N,?_⟩
  intro m hm g
  obtain ⟨a⟩ := g.data
  have hsize : D < g.h := by
    have hd : 0 < Data.sizeExp U := by unfold Data.sizeExp; linarith [height_pos U]
    apply (mul_lt_mul_iff_right₀ hd).mp
    apply Real.exp_lt_exp.mp
    exact (hN.trans_le (by exact_mod_cast hm : (N:ℝ) ≤ m)).trans_le (a.size_bound b)
  have hh : 12 ≤ (u^2)^2*g.h := by
    rw [mul_comm,← div_le_iff₀ hβ]
    exact (le_max_right _ _).trans hsize.le
  have hi : 96*u^2*g.h < g.order := by
    apply (mul_lt_mul_iff_right₀ (pow_pos hp 2)).mp
    have h1 : u^2 ≤ u := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (pow_pos hp 2) g.hpos).le
    linarith [g.order_large a b,congrArg (· * g.h) he,g.hpos]
  refine no_balance a b hu hu' he hh hi
    (h g a ((le_max_left _ _).trans hsize.le) (by linarith) ?_)
  have hb : (u^2)^2 ≤ 96*u^2 := by nlinarith [sq_nonneg u, pow_le_pow_left₀ hu.le hu' 2]
  exact (mul_le_mul_of_nonneg_right hb g.hpos.le).trans_lt hi

/-- In fact the upper bound also applies if the nondegeneracy assumption
    in the definition of an exception is dropped. -/
lemma sublinear {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℝ, Exception n q → q < c*n := by
  obtain ⟨N,h⟩ := cutoff hc
  refine ⟨N,?_⟩
  intro m hm q hq
  by_contra! he
  obtain ⟨g⟩ := get_network hc he hq
  exact h m hm g
end Network
end CTLNSublinear
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_ctln_clique_rule_threshold_linear.main) := by
  rintro ⟨c,hc,N,h⟩
  obtain ⟨K,hK⟩ := CTLNSublinear.Network.sublinear hc
  obtain ⟨q,hq,hx⟩ := h (max K N) (le_max_right _ _)
  exact (not_lt.mpr hq) (hK _ (le_max_left _ _) q hx)

