import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2: hypothesis H2 of reduction benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1
-- Credit: @bigdog69-lab
-- H2 := ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 7 → (verts H).card = 26 → 2 ≤ (H.filter (fun c => (H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))).card = 4)).card →     (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →     (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧       (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧       ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →     (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧       2 ≤ (cellsOf u ∩ cellsOf v).card) →     ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,       (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →       traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

/-
Seven-cell Hückel energy. Start from the two interior sites that share
two cells. They force a rhombus. Three rounds of connected growth,
each verified up to symmetries of the lattice, exhaust the possibilities.
Apply the vertex bound before doing the spectral calculations.

The named six-cell development below supplies the matrix and integral
identities. Here the determinant computation merges shifted Fourier tables
and the loss test spends only nonzero coefficients. Every allocation is
verified after unpacking its integer keys. The graph, spanning tree, table
entries and growth witnesses are ordinary data checked in the kernel.
The final inequality applies to real phases, including the endpoints.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391768
-- Adapted from the six-cell proof, head 5c9121ae9a65f3932265f839a01d0f295cea4ba3.
-- Reuse its Coulson formula, lattice isometries and exact Gram-table certificate verifier.
noncomputable section
open scoped BigOperators
open MeasureTheory Set Filter
namespace HuckelEnergy59
def kernel (a t:ℝ):ℝ := Real.log (1+(a*t)^2)/t^2
lemma kernel_nonneg (a t:ℝ):0≤ kernel a t:=by
  unfold kernel
  exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg (a*t)])) (sq_nonneg _)
lemma kernel_one_small (t:ℝ) (ht:0<t):kernel 1 t≤1:=by
  unfold kernel
  rw [one_mul,div_le_iff₀ (sq_pos_of_pos ht),one_mul]
  have H:=Real.log_le_sub_one_of_pos (show 0<1+t^2 by positivity)
  linarith
lemma log_one_add_sq_bound {t:ℝ} (ht:1≤ t):
    Real.log (1+t^2)≤6*Real.sqrt t:=by
  have hp:0<t:=by linarith
  have hs:0<Real.sqrt t:=Real.sqrt_pos.2 hp
  have hs1:1≤ Real.sqrt t:=by
    exact (Real.le_sqrt (by norm_num) hp.le).2 (by simpa)
  have H1:1+t^2≤2*t^2:=by nlinarith
  have H2:=Real.log_le_log (show 0<1+t^2 by positivity) H1
  rw [Real.log_mul (by norm_num) (ne_of_gt (sq_pos_of_pos hp)),Real.log_pow] at H2
  have H3:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have H4:=Real.log_le_sub_one_of_pos hs
  have He:Real.log t=2*Real.log (Real.sqrt t):=by
    calc Real.log t = Real.log ((Real.sqrt t)^2) := by rw [Real.sq_sqrt hp.le]
      _ = 2*Real.log (Real.sqrt t) := by rw [Real.log_pow]; norm_num
  rw [He] at H2
  norm_num at H2
  linarith
lemma kernel_one_large {t:ℝ} (ht:1<t):
    kernel 1 t ≤ 6*t ^ (-(3/2):ℝ) := by
  have hp:0<t:=by linarith
  have H:=log_one_add_sq_bound ht.le
  unfold kernel
  rw [one_mul]
  have He:Real.sqrt t/t^2=t ^ (-(3/2):ℝ):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub hp]
    norm_num
  calc Real.log (1+t^2)/t^2 ≤ (6*Real.sqrt t)/t^2 :=
        div_le_div_of_nonneg_right H (sq_nonneg _)
    _ = _ := by rw [mul_div_assoc,He]
lemma measurable_kernel (a:ℝ):Measurable (kernel a):=by
  unfold kernel
  fun_prop
lemma integrable_kernel_one : IntegrableOn (kernel 1) (Ioi (0:ℝ)):=by
  have hsmall:IntegrableOn (kernel 1) (Ioc (0:ℝ) 1):=by
    have H:IntegrableOn (fun _ : ℝ=> (1:ℝ)) (Ioc (0:ℝ) 1) :=
      integrableOn_const (by exact measure_Ioc_lt_top.ne)
    apply H.mono' (measurable_kernel 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg 1 t)]
    exact kernel_one_small t ht.1
  have hlarge:IntegrableOn (kernel 1) (Ioi (1:ℝ)):=by
    have H:IntegrableOn (fun t:ℝ=>6*t^(-(3/2):ℝ)) (Ioi (1:ℝ)):=
      (integrableOn_Ioi_rpow_of_lt (by norm_num: (-(3/2):ℝ)< -1) (by norm_num: (0:ℝ)<1)).const_mul 6
    apply H.mono' (measurable_kernel 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg 1 t)]
    exact kernel_one_large ht
  have he:Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0:=by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      by_cases ht:t≤1
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  rw [←he]
  exact hsmall.union hlarge
lemma kernel_scale (a t:ℝ) (ha:0<a):
    kernel a t=a^2*kernel 1 (a*t):=by
  by_cases ht:t=0
  · simp [ht,kernel]
  · unfold kernel
    rw [one_mul]
    field_simp
lemma integrable_kernel (a:ℝ) (ha:0≤ a):IntegrableOn (kernel a) (Ioi (0:ℝ)):=by
  rcases ha.eq_or_lt with rfl|ha
  · have hz:kernel 0 = 0 := by funext t; simp [kernel]
    rw [hz]
    exact integrable_zero ℝ ℝ _
  · have H:IntegrableOn (fun t=>kernel 1 (a*t)) (Ioi (0:ℝ)):=
      (integrableOn_Ioi_comp_mul_left_iff (kernel 1) 0 ha).2 (by simpa using integrable_kernel_one)
    have H' := H.const_mul (a^2)
    have he:kernel a=(fun t=>a^2*kernel 1 (a*t)):=funext (fun t=>kernel_scale a t ha)
    rw [he]
    exact H'
def C:ℝ:=∫ t in Ioi (0:ℝ),kernel 1 t
lemma C_pos:0<C:=by
  unfold C
  rw [integral_pos_iff_support_of_nonneg (kernel_nonneg 1) integrable_kernel_one]
  have hsub:Ioo (0:ℝ) 1⊆Function.support (kernel 1):=by
    intro t ht
    apply ne_of_gt
    unfold kernel
    rw [one_mul]
    exact div_pos (Real.log_pos (by nlinarith [sq_pos_of_pos ht.1])) (sq_pos_of_pos ht.1)
  have H:0<volume.restrict (Ioi (0:ℝ)) (Ioo (0:ℝ) 1):=by
    rw [Measure.restrict_apply measurableSet_Ioo,show Ioo (0:ℝ) 1 ∩ Ioi 0=Ioo 0 1 by ext t; simp only [mem_inter_iff,mem_Ioo,mem_Ioi]; tauto,Real.volume_Ioo]
    norm_num
  exact H.trans_le (measure_mono hsub)
lemma integral_kernel (a:ℝ) (ha:0≤ a):
    (∫ t in Ioi (0:ℝ),kernel a t)=a*C:=by
  rcases ha.eq_or_lt with rfl|ha
  · simp [kernel]
  · simp_rw [kernel_scale a _ ha]
    rw [integral_const_mul,integral_comp_mul_left_Ioi _ 0 ha,mul_zero]
    unfold C
    rw [smul_eq_mul]
    field_simp
theorem sum_le_of_product {ι κ:Type*} [Fintype ι] [Fintype κ]
    (a:ι→ℝ) (b:κ→ℝ) (ha:∀ i,0≤ a i) (hb:∀ j,0≤ b j)
    (hprod:∀ t>0, (∏ i, (1+(a i*t)^2))≤∏ j,(1+(b j*t)^2)):
    (∑ i,a i)≤∑ j,b j:=by
  classical
  have hA:IntegrableOn (fun t=>∑ i,kernel (a i) t) (Ioi (0:ℝ)):=
    integrable_finsetSum _ (fun i _=>integrable_kernel (a i) (ha i))
  have hB:IntegrableOn (fun t=>∑ j,kernel (b j) t) (Ioi (0:ℝ)):=
    integrable_finsetSum _ (fun j _=>integrable_kernel (b j) (hb j))
  have hmono:∀ t∈Ioi (0:ℝ),(∑ i,kernel (a i) t)≤∑ j,kernel (b j) t:=by
    intro t ht
    have hlog:=Real.log_le_log (Finset.prod_pos (fun i _=>show 0<1+(a i*t)^2 by positivity)) (hprod t ht)
    rw [Real.log_prod (fun i _=>ne_of_gt (show 0<1+(a i*t)^2 by positivity)),
        Real.log_prod (fun j _=>ne_of_gt (show 0<1+(b j*t)^2 by positivity))] at hlog
    simp only [kernel,←Finset.sum_div]
    exact div_le_div_of_nonneg_right hlog (sq_nonneg _)
  have H:=setIntegral_mono_on hA hB measurableSet_Ioi hmono
  rw [integral_finsetSum _ (fun i _=>integrable_kernel (a i) (ha i)),
      integral_finsetSum _ (fun j _=>integrable_kernel (b j) (hb j))] at H
  simp_rw [integral_kernel _ (ha _)] at H
  simp_rw [integral_kernel _ (hb _)] at H
  rw [←Finset.sum_mul,←Finset.sum_mul] at H
  exact le_of_mul_le_mul_right H C_pos
end HuckelEnergy59
end

noncomputable section
open scoped BigOperators
open Matrix Unitary
namespace HuckelMatrixEnergy59
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def energy (A:Matrix ι ι ℂ):ℝ := (A.charpoly.roots.map fun z=>‖z‖).sum
lemma energy_eq_eigen_sum (A:Matrix ι ι ℂ) (hA:A.IsHermitian):
    energy A=∑ i,|hA.eigenvalues i|:=by
  unfold energy
  rw [hA.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  change (Finset.univ.val.map (fun i=>‖((hA.eigenvalues i):ℂ)‖)).sum=_
  simp
lemma det_shift_eigen (A:Matrix ι ι ℂ) (hA:A.IsHermitian) (c:ℂ):
    (1+c•A).det=∏ i,(1+c*(hA.eigenvalues i:ℂ)):=by
  let D:Matrix ι ι ℂ:=Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ))
  let U:=hA.eigenvectorUnitary
  have hD:A=conjStarAlgAut ℂ _ U D:=hA.spectral_theorem
  have hshift:1+c•A=conjStarAlgAut ℂ _ U (1+c•D):=by
    rw [map_add,map_one,map_smul,←hD]
  rw [hshift,conjStarAlgAut_apply]
  have hu:((star (U:Matrix ι ι ℂ))*(U:Matrix ι ι ℂ)).det=1:=by
    rw [Unitary.coe_star_mul_self,Matrix.det_one]
  rw [Matrix.det_mul] at hu
  rw [Matrix.det_mul,Matrix.det_mul]
  have he:(1+c•D:Matrix ι ι ℂ)=Matrix.diagonal (fun i=>1+c*(hA.eigenvalues i:ℂ)):=by
    ext i j
    by_cases hij:i=j
    · subst j
      simp [D,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    · simp [D,Matrix.one_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne,hij]
  rw [he,Matrix.det_diagonal]
  calc _ = ((star (U:Matrix ι ι ℂ)).det*(U:Matrix ι ι ℂ).det)*
      ∏ i,(1+c*(hA.eigenvalues i:ℂ)) := by ring
    _ = _ := by rw [hu,one_mul]
lemma norm_sq_factor (t x:ℝ):
    ‖(1+(t:ℂ)*Complex.I*(x:ℂ))‖^2=1+(|x| *t)^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring_nf
  rw [sq_abs]
lemma det_shift_norm_sq (A:Matrix ι ι ℂ) (hA:A.IsHermitian) (t:ℝ):
    ‖(1+((t:ℂ)*Complex.I)•A).det‖^2=
      ∏ i,(1+(|hA.eigenvalues i| *t)^2):=by
  rw [det_shift_eigen A hA,norm_prod,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  exact norm_sq_factor t (hA.eigenvalues i)
theorem energy_le_of_det_shift (A B:Matrix ι ι ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian)
    (h:∀ t:ℝ,0<t→‖(1+((t:ℂ)*Complex.I)•A).det‖≤‖(1+((t:ℂ)*Complex.I)•B).det‖):
    energy A≤ energy B:=by
  rw [energy_eq_eigen_sum A hA,energy_eq_eigen_sum B hB]
  apply HuckelEnergy59.sum_le_of_product (fun i=>|hA.eigenvalues i|) (fun i=>|hB.eigenvalues i|)
      (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
  intro t ht
  rw [←det_shift_norm_sq A hA,←det_shift_norm_sq B hB]
  exact pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2
end HuckelMatrixEnergy59
end

noncomputable section
open scoped BigOperators
open Matrix Equiv
namespace HuckelCycleDet59
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def adj (E:ι→ι→Prop):Matrix ι ι ℂ :=fun i j=>if E i j then 1 else 0
def good (E:ι→ι→Prop) (σ:Perm ι):Prop :=∀ i,σ i≠i→E (σ i) i
lemma cycle_phase (n:ℕ) (hn:n%4=2):
    (-1:ℂ)^(n+1)*Complex.I^n=1:=by
  have he:n=4*(n/4)+2:=by omega
  have hi:Complex.I^4=1:=by
    rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]
    norm_num
  have hm:(-1:ℂ)^4=1:=by norm_num
  conv_lhs => rw [he]
  simp only [pow_add,pow_mul,hi,hm,one_pow,pow_one,one_mul,Complex.I_sq]
  norm_num
lemma multiset_phase (s:Multiset ℕ) (hs:∀ n∈s,n%4=2):
    (-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum=1:=by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn:=hs n (by simp)
    have ht:=ih (fun m hm=>hs m (by simp [hm]))
    rw [Multiset.sum_cons,Multiset.card_cons]
    rw [show n+s.sum+(s.card+1)=(n+1)+(s.sum+s.card) by omega,pow_add,pow_add Complex.I]
    calc _ = ((-1:ℂ)^(n+1)*Complex.I^n)*((-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum):=by ring
      _=1:=by rw [cycle_phase n hn,ht,mul_one]
theorem perm_phase (σ:Perm ι) (h:∀ n∈σ.cycleType,n%4=2):
    ((↑(Perm.sign σ):ℤ):ℂ)*Complex.I^σ.support.card=1:=by
  rw [Perm.sign_of_cycleType,←Perm.sum_cycleType]
  push_cast
  exact multiset_phase _ h
lemma diag_shift_apply (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (c:ℂ) (i:ι):
    (1+c•adj E:Matrix ι ι ℂ) i i=1:=by
  simp [adj,hirr i,Matrix.one_apply,Matrix.smul_apply]
lemma off_shift_apply (E:ι→ι→Prop) (c:ℂ) {i j:ι} (hne:i≠j):
    (1+c•adj E:Matrix ι ι ℂ) i j=if E i j then c else 0:=by
  simp [adj,Matrix.one_apply,Matrix.smul_apply,hne]
lemma shift_prod (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (σ:Perm ι) (c:ℂ):
    (∏ i,(1+c•adj E:Matrix ι ι ℂ) (σ i) i)=
      if good E σ then c^σ.support.card else 0:=by
  classical
  by_cases hg:good E σ
  · rw [if_pos hg]
    rw [←Finset.prod_subset (Finset.subset_univ σ.support) (f:=fun i=>(1+c•adj E:Matrix ι ι ℂ) (σ i) i)]
    · rw [←Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      have hne:=Perm.mem_support.mp hi
      rw [off_shift_apply E c hne,if_pos (hg i hne)]
    · intro i _ hi
      have he:σ i=i:=Perm.notMem_support.mp hi
      rw [he,diag_shift_apply E hirr]
  · rw [if_neg hg]
    unfold good at hg
    push Not at hg
    obtain ⟨i,hne,hno⟩:=hg
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [off_shift_apply E c hne,if_neg hno]
lemma weighted_shift_prod_norm (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (M:Matrix ι ι ℂ)
    (hM:∀ i j,‖M i j‖=if E i j then 1 else 0) (σ:Perm ι) (c:ℂ):
    ‖∏ i,(1+c•M:Matrix ι ι ℂ) (σ i) i‖=
      if good E σ then ‖c‖^σ.support.card else 0:=by
  classical
  have hdiag (i:ι):M i i=0:=norm_eq_zero.mp (by rw [hM,if_neg (hirr i)])
  have hnorm (i j:ι) (hne:i≠j):‖(1+c•M:Matrix ι ι ℂ) i j‖=if E i j then ‖c‖ else 0:=by
    simp [Matrix.one_apply,hne,Matrix.smul_apply,smul_eq_mul,norm_mul,hM]
  rw [norm_prod]
  by_cases hg:good E σ
  · rw [if_pos hg]
    rw [←Finset.prod_subset (Finset.subset_univ σ.support) (f:=fun i=>‖(1+c•M:Matrix ι ι ℂ) (σ i) i‖)]
    · rw [←Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      have hne:=Perm.mem_support.mp hi
      rw [hnorm _ _ hne,if_pos (hg i hne)]
    · intro i _ hi
      have he:σ i=i:=Perm.notMem_support.mp hi
      simp [he,Matrix.one_apply,Matrix.smul_apply,hdiag]
  · rw [if_neg hg]
    unfold good at hg
    push Not at hg
    obtain ⟨i,hne,hno⟩:=hg
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hnorm _ _ hne,if_neg hno]
lemma norm_sign (σ:Perm ι):‖((↑(Perm.sign σ):ℤ):ℂ)‖=1:=by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]
theorem det_shift_le (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (M:Matrix ι ι ℂ)
    (hM:∀ i j,‖M i j‖=if E i j then 1 else 0)
    (hcycle:∀ σ:Perm ι,good E σ→∀ n∈σ.cycleType,n%4=2)
    (t:ℝ) (ht:0≤ t):
    ‖(1+((t:ℂ)*Complex.I)•M).det‖≤‖(1+((t:ℂ)*Complex.I)•adj E).det‖:=by
  classical
  let c:ℂ:=(t:ℂ)*Complex.I
  let S:ℝ:=∑ σ:Perm ι,if good E σ then t^σ.support.card else 0
  have hS:0≤ S:=Finset.sum_nonneg (fun σ _=>by split_ifs <;> positivity)
  have hc:‖c‖=t:=by simp [c,abs_of_nonneg ht]
  have hbound:‖(1+c•M).det‖≤ S:=by
    rw [Matrix.det_apply']
    calc _ ≤ ∑ σ:Perm ι,‖((↑(Perm.sign σ):ℤ):ℂ)*(∏ i,(1+c•M:Matrix ι ι ℂ) (σ i) i)‖:=norm_sum_le _ _
      _=S:=by
        simp_rw [norm_mul,norm_sign,one_mul,weighted_shift_prod_norm E hirr M hM,hc]
        rfl
  have hdet:(1+c•adj E).det=(S:ℂ):=by
    rw [Matrix.det_apply']
    unfold S
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    rw [shift_prod E hirr σ c]
    split_ifs with hg
    · have H:=perm_phase σ (hcycle σ hg)
      dsimp [c]
      rw [mul_pow]
      calc _ = (((↑(Perm.sign σ):ℤ):ℂ)*Complex.I^σ.support.card)*(t:ℂ)^σ.support.card:=by ring
        _=_:=by rw [H,one_mul]; norm_cast
    · simp
  change ‖(1+c•M).det‖≤‖(1+c•adj E).det‖
  rwa [hdet,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS]
theorem energy_le_of_cycles (E:ι→ι→Prop) (hirr:∀ i,¬E i i) (M:Matrix ι ι ℂ)
    (hM:∀ i j,‖M i j‖=if E i j then 1 else 0)
    (hHerm:M.IsHermitian) (hAdj:(adj E).IsHermitian)
    (hcycle:∀ σ:Perm ι,good E σ→∀ n∈σ.cycleType,n%4=2):
    HuckelMatrixEnergy59.energy M≤ HuckelMatrixEnergy59.energy (adj E):=
  HuckelMatrixEnergy59.energy_le_of_det_shift M (adj E) hHerm hAdj
    (fun t ht=>det_shift_le E hirr M hM hcycle t ht.le)
end HuckelCycleDet59
end

noncomputable section
open scoped BigOperators
open Matrix Equiv
namespace HuckelH2Bridge59
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
local instance (p:Prop):Decidable p:=Classical.propDecidable p
lemma edge_symm (H:Finset (ℤ×ℤ)) (u v:ℤ×ℤ×Bool):
    IsEdge H u v↔IsEdge H v u := by
  unfold IsEdge
  rw [Finset.inter_comm (cellsOf v) (cellsOf u),ne_comm]
theorem hamiltonian_hermitian (H:Finset (ℤ×ℤ))
    (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):
    (hamiltonian H θ).IsHermitian:=by
  rw [Matrix.IsHermitian.ext_iff]
  intro u v
  unfold hamiltonian
  by_cases h:IsEdge H u v
  · have hh: IsEdge H v u:=(edge_symm H u v).mp h
    rw [if_pos hh,if_pos h]
    change (starRingEnd ℂ) (Complex.exp (Complex.I*(θ v u:ℂ)))=_
    rw [←Complex.exp_conj,hs u v]
    congr 1
    simp
  · have hh:¬IsEdge H v u:=fun ha=>h ((edge_symm H u v).mpr ha)
    rw [if_neg hh,if_neg h,star_zero]
lemma hamiltonian_norm (H:Finset (ℤ×ℤ)) (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ)
    (u v:verts H):‖hamiltonian H θ u v‖=if IsEdge H u v then 1 else 0 := by
  unfold hamiltonian
  split_ifs with h
  · rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  · norm_num
lemma hamiltonian_zero (H:Finset (ℤ×ℤ)):
    hamiltonian H (fun _ _=>0)=HuckelCycleDet59.adj (fun u v:verts H=>IsEdge H u v):=by
  ext u v
  simp [hamiltonian,HuckelCycleDet59.adj]
def CataCycleParity : Prop :=
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→2≤ H.card→
    (∀ v∈verts H,(cellsOf v∩H).card≤2)→
      ∀ σ:Perm (verts H),HuckelCycleDet59.good (fun u v:verts H=>IsEdge H u v) σ→
      ∀ n∈σ.cycleType,n%4=2
theorem H2_of_cycle_parity (h:CataCycleParity):H2:=by
  intro H hB hcard hC θ hs _
  let E:verts H→verts H→Prop:=fun u v=>IsEdge H u v
  have hirr (u:verts H):¬E u u:=by simp [E,IsEdge]
  have hA:=hamiltonian_hermitian H θ hs
  have hB0:=hamiltonian_hermitian H (fun _ _=>0) (by simp)
  rw [hamiltonian_zero] at hB0
  have he:=HuckelCycleDet59.energy_le_of_cycles E hirr (hamiltonian H θ)
    (hamiltonian_norm H θ) hA hB0 (h H hB hcard hC)
  change traceAbs (hamiltonian H θ)≤_
  rw [hamiltonian_zero]
  exact he
end HuckelH2Bridge59
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators
namespace HuckelLattice59
abbrev V := ℤ×ℤ×Bool
abbrev Cell := ℤ×ℤ
lemma vertex_cell_iff (v:V) (c:Cell):
    v∈corners c↔c∈cellsOf v:=by
  rcases v with ⟨a,b,s⟩
  rcases c with ⟨x,y⟩
  cases s <;> simp [corners,cellsOf,Prod.ext_iff] <;> omega
lemma vertex_membership (H:Finset Cell) (v:V):
    v∈verts H↔∃ c∈H,c∈cellsOf v :=by
  simp only [verts,Finset.mem_biUnion,vertex_cell_iff]
lemma cells_card (v:V):(cellsOf v).card=3:=by
  rcases v with ⟨a,b,s⟩
  cases s <;> simp [cellsOf,Finset.card_insert_of_notMem,Prod.ext_iff]
lemma same_orientation_inter_le_one (u v:V) (hne:u≠v) (hs:u.2.2=v.2.2):
    (cellsOf u∩cellsOf v).card≤1:=by
  rcases u with ⟨a,b,s⟩
  rcases v with ⟨x,y,t⟩
  change s=t at hs
  subst t
  by_contra! hn
  obtain ⟨p,q,hp,hq,hpq⟩:=Finset.one_lt_card_iff.mp hn
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  cases s <;> simp only [cellsOf,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq,not_and] at hp hq hpq hne <;> grind
theorem edge_opposite_orientation (H:Finset Cell) (u v:V) (h:IsEdge H u v):
    u.2.2≠v.2.2:=by
  intro he
  have H:=same_orientation_inter_le_one u v h.1 he
  have hcard:=h.2.1
  omega
lemma opposite_shared_two_iff (a b x y:ℤ):
    (cellsOf (a,b,true)∩cellsOf (x,y,false)).card=2↔
      (x=a∧y=b)∨(x=a-1∧y=b)∨(x=a∧y=b-1):=by
  constructor
  · intro h
    have hn:1<(cellsOf (a,b,true)∩cellsOf (x,y,false)).card:=by omega
    obtain ⟨p,q,hp,hq,hpq⟩:=Finset.one_lt_card_iff.mp hn
    rcases p with ⟨p₁,p₂⟩
    rcases q with ⟨q₁,q₂⟩
    simp only [cellsOf,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq,not_and] at hp hq hpq
    grind
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp [cellsOf,Finset.insert_inter,Finset.singleton_inter,Prod.ext_iff,Finset.card_insert_of_notMem]
    · simp [cellsOf,Finset.insert_inter,Finset.singleton_inter,Prod.ext_iff,Finset.card_insert_of_notMem]
    · simp [cellsOf,Finset.insert_inter,Finset.singleton_inter,Prod.ext_iff,Finset.card_insert_of_notMem]
end HuckelLattice59
end
section
namespace HuckelGramPolyBase77
def elemSym : List ℕ→ℕ→ℕ
  | _,0=>1
  | [],_+1=>0
  | x::xs,k+1=>elemSym xs (k+1)+x*elemSym xs k
abbrev Poly:=List ℤ
abbrev PTable:=List (ℕ×Poly)
def coefAt (p:Poly) (k:ℕ):ℤ:=(p[k]?).getD 0
def addPad : Poly→Poly→Poly
  | [],q=>q
  | p,[]=>p
  | x::xs,y::ys=>(x+y)::addPad xs ys
lemma coefAt_addPad (p q:Poly) (k:ℕ):
    coefAt (addPad p q) k=coefAt p k+coefAt q k:=by
  induction p generalizing q k with
  | nil=>simp [addPad,coefAt]
  | cons x xs ih=>
    cases q with
    | nil=>simp [addPad,coefAt]
    | cons y ys=>
      cases k with
      | zero=>simp [addPad,coefAt]
      | succ k=>exact ih ys k
lemma coefAt_scale (c:ℤ) (p:Poly) (k:ℕ):
    coefAt (p.map (c*·)) k=c*coefAt p k:=by
  induction p generalizing k with
  | nil=>simp [coefAt]
  | cons x xs ih=>
    cases k with
    | zero=>simp [coefAt]
    | succ k=>exact ih k
def fixedPoly : List ℕ→Poly
  | []=>[1]
  | x::xs=>let p:=fixedPoly xs;addPad p (0::p.map (fun y=>(x:ℤ)*y))
lemma coefAt_fixed (ds:List ℕ) (k:ℕ):coefAt (fixedPoly ds) k=(elemSym ds k:ℤ):=by
  induction ds generalizing k with
  | nil=>cases k <;> simp [fixedPoly,coefAt,elemSym]
  | cons x xs ih=>
    rw [fixedPoly,coefAt_addPad]
    cases k with
    | zero=>rw [ih];simp [coefAt,elemSym]
    | succ k=>
      change coefAt (fixedPoly xs) (k+1)+coefAt ((fixedPoly xs).map ((x:ℤ)*·)) k=_
      rw [coefAt_scale,ih,ih,elemSym]
      rfl
lemma coefAt_shift (m:ℕ) (p:Poly) (k:ℕ):
    coefAt (List.replicate m 0++p) k=if m≤ k then coefAt p (k-m) else 0:=by
  induction m generalizing k with
  | zero=>simp
  | succ m ih=>
    cases k with
    | zero=>simp [coefAt,List.replicate_succ]
    | succ k=>
      simp only [List.replicate_succ,List.cons_append,coefAt,List.getElem?_cons_succ,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      exact ih k
def rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ):Poly:=
  List.replicate m 0++(fixedPoly ds).map (sg*·)
lemma coefAt_rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ) (k:ℕ):
    coefAt (rowPoly m sg ds) k=sg*((if m≤ k then elemSym ds (k-m) else 0:ℕ):ℤ):=by
  rw [rowPoly,coefAt_shift,coefAt_scale,coefAt_fixed]
  split_ifs <;> simp
end HuckelGramPolyBase77
end

section
open HuckelGramPolyBase77
namespace HuckelGramPolyAgg77
abbrev NTable:=List (ℕ×ℤ)
def addN (key:ℕ) (v:ℤ):NTable→NTable
  | []=>[(key,v)]
  | (j,w)::xs=>if key=j then (j,w+v)::xs else (j,w)::addN key v xs
def aggN (t:NTable):NTable:=t.foldl (fun a p=>addN p.1 p.2 a) []
def addP (key:ℕ) (p:Poly):PTable→PTable
  | []=>[(key,p)]
  | (j,q)::xs=>if key=j then (j,addPad q p)::xs else (j,q)::addP key p xs
def select (k:ℕ) (t:PTable):NTable:=t.map (fun p=>(p.1,coefAt p.2 k))
lemma select_addP (k j:ℕ) (p:Poly) (t:PTable):
    select k (addP j p t)=addN j (coefAt p k) (select k t):=by
  induction t with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨i,q⟩
    by_cases h:j=i
    · simp [select,addP,addN,h,coefAt_addPad]
    · simp only [addP,h,if_false]
      change (i,coefAt q k)::select k (addP j p xs)=_
      rw [ih]
      simp [select,addN,h]
def polyAgg (t:PTable):PTable:=t.foldl (fun a p=>addP p.1 p.2 a) []
lemma select_fold (k:ℕ) (t acc:PTable):
    select k (t.foldl (fun a p=>addP p.1 p.2 a) acc)=
      (select k t).foldl (fun a p=>addN p.1 p.2 a) (select k acc):=by
  induction t generalizing acc with
  | nil=>rfl
  | cons p t ih=>
    rw [List.foldl_cons,ih,select_addP]
    rfl
lemma select_polyAgg (k:ℕ) (t:PTable):select k (polyAgg t)=aggN (select k t):=select_fold k t []
end HuckelGramPolyAgg77
end

section
namespace HuckelWidePack74
def base (r:ℕ):ℕ:=2*r+1
def pack (r:ℕ):List ℤ→ℕ
  | []=>0
  | x::xs=>(x+(r:ℤ)).toNat+base r*pack r xs
def unpack (r:ℕ):ℕ→ℕ→List ℤ
  | 0,_=>[]
  | m+1,b=>(Int.ofNat (b%base r)-(r:ℤ))::unpack r m (b/base r)
def signedPack (r:ℕ):List ℤ→ℤ
  | []=>0
  | x::xs=>x+(base r:ℤ)*signedPack r xs
def offset (r:ℕ):ℕ→ℕ
  | 0=>0
  | m+1=>r+base r*offset r m
lemma unpack_pack (r:ℕ) (xs:List ℤ) (h:∀ x∈xs,-(r:ℤ)≤ x∧x≤(r:ℤ)):
    unpack r xs.length (pack r xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:((x+(r:ℤ)).toNat:ℤ)=x+(r:ℤ):=Int.toNat_of_nonneg (by omega)
    have hlt:(x+(r:ℤ)).toNat<base r:=by unfold base;omega
    have hm:((x+(r:ℤ)).toNat+base r*pack r xs)%base r=(x+(r:ℤ)).toNat:=by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
    have hd:((x+(r:ℤ)).toNat+base r*pack r xs)/base r=pack r xs:=by
      rw [Nat.add_mul_div_left _ _ (by unfold base;omega),Nat.div_eq_of_lt hlt,zero_add]
    simp only [List.length_cons,pack,unpack,hm,hd,ih (fun z hz=>h z (by simp [hz]))]
    congr 1
    change ((x+(r:ℤ)).toNat:ℤ)-(r:ℤ)=x
    rw [ht];ring
lemma signed_offset_pack (r:ℕ) (xs:List ℤ) (h:∀ x∈xs,-(r:ℤ)≤ x∧x≤(r:ℤ)):
    (pack r xs:ℤ)=signedPack r xs+(offset r xs.length:ℤ):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:((x+(r:ℤ)).toNat:ℤ)=x+(r:ℤ):=Int.toNat_of_nonneg (by omega)
    simp only [pack,signedPack,List.length_cons,offset,Nat.cast_add,Nat.cast_mul]
    rw [ht,ih (fun z hz=>h z (by simp [hz]))]
    ring
lemma signedPack_neg (r:ℕ) (xs:List ℤ):signedPack r (xs.map Neg.neg)= -signedPack r xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,signedPack,ih];ring
lemma signedPack_add (r:ℕ) (xs ys:List ℤ) (hl:xs.length=ys.length):
    signedPack r (List.zipWith (·+·) xs ys)=signedPack r xs+signedPack r ys:=by
  induction xs generalizing ys with
  | nil=>
    cases ys with
    | nil=>rfl
    | cons y ys=>simp at hl
  | cons x xs ih=>
    cases ys with
    | nil=>simp at hl
    | cons y ys=>
      simp only [List.zipWith_cons_cons,signedPack,ih ys (by simpa using hl)]
      ring
lemma signedPack_zero (r m:ℕ):signedPack r (List.replicate m 0)=0:=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [List.replicate_succ,signedPack,ih]
lemma unpack_signed (r:ℕ) (xs:List ℤ) (h:∀ x∈xs,-(r:ℤ)≤ x∧x≤(r:ℤ)):
    unpack r xs.length (offset r xs.length+(signedPack r xs).natAbs)=
      (if 0 ≤ signedPack r xs then xs else xs.map Neg.neg):=by
  by_cases he:0 ≤ signedPack r xs
  · rw [if_pos he]
    have hh:=signed_offset_pack r xs h
    have hc:((signedPack r xs).natAbs:ℤ)=signedPack r xs:=Int.natAbs_of_nonneg he
    have hp:offset r xs.length+(signedPack r xs).natAbs=pack r xs:=by omega
    rw [hp]
    exact unpack_pack _ _ h
  · rw [if_neg he]
    have hn:∀ x∈xs.map Neg.neg,-(r:ℤ)≤ x∧x≤(r:ℤ):=by
      intro x hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      have :=h a ha
      omega
    have hh:=signed_offset_pack r (xs.map Neg.neg) hn
    rw [signedPack_neg,List.length_map] at hh
    have hc:((signedPack r xs).natAbs:ℤ)= -signedPack r xs:=Int.ofNat_natAbs_of_nonpos (by omega)
    have hp:offset r xs.length+(signedPack r xs).natAbs=pack r (xs.map Neg.neg):=by omega
    rw [hp]
    simpa using unpack_pack r (xs.map Neg.neg) hn
end HuckelWidePack74
end

noncomputable section
open scoped BigOperators ComplexOrder
open Matrix Equiv
namespace HuckelBipartiteDet61
variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
theorem block_det_shift (B:Matrix X Y ℂ) (t:ℝ):
    (1+((t:ℂ)*Complex.I)•(Matrix.fromBlocks 0 B Bᴴ 0)).det=
      (1+(t:ℂ)^2•(Bᴴ*B)).det:=by
  rw [Matrix.fromBlocks_smul,smul_zero,smul_zero,←Matrix.fromBlocks_one,Matrix.fromBlocks_add]
  simp only [add_zero,zero_add]
  rw [Matrix.det_fromBlocks_one₁₁,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he:((t:ℂ)*Complex.I)*((t:ℂ)*Complex.I)= -(t:ℂ)^2:=by
    calc _=(t:ℂ)^2*Complex.I^2:=by ring
      _=_:=by rw [Complex.I_sq];ring
  rw [he,neg_smul,sub_neg_eq_add]
theorem block_det_pos (B:Matrix X Y ℂ) (t:ℝ):
    0<(1+((t:ℂ)*Complex.I)•(Matrix.fromBlocks 0 B Bᴴ 0)).det:=by
  rw [block_det_shift]
  have he:(t:ℂ)^2•(Bᴴ*B)=
      ((t:ℂ)•B)ᴴ*((t:ℂ)•B):=by
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  rw [he]
  exact (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)).det_pos
theorem bipartite_det_pos (M:Matrix X X ℂ) (hM:M.IsHermitian) (color:X→Bool)
    (hz:∀ i j,color i=color j→M i j=0) (t:ℝ):
    0<(1+((t:ℂ)*Complex.I)•M).det:=by
  classical
  let L:Type _ := {i:X // color i=true}
  let R:Type _ := {i:X // ¬color i=true}
  let e:L⊕R≃X:=Equiv.sumCompl (fun i=>color i=true)
  let B:Matrix L R ℂ:=fun i j=>M i.val j.val
  have he:M.submatrix e e=Matrix.fromBlocks 0 B Bᴴ 0:=by
    ext i j
    cases i with
    | inl i=>
      cases j with
      | inl j=>exact hz i.val j.val (i.property.trans j.property.symm)
      | inr j=>rfl
    | inr i=>
      cases j with
      | inl j=>exact ((Matrix.IsHermitian.ext_iff.mp hM) _ _).symm
      | inr j=>
        have hi:color i.val=false:=Bool.eq_false_iff.mpr i.property
        have hj:color j.val=false:=Bool.eq_false_iff.mpr j.property
        exact hz _ _ (hi.trans hj.symm)
  have hshift:(1+((t:ℂ)*Complex.I)•M).submatrix e e=
      1+((t:ℂ)*Complex.I)•(Matrix.fromBlocks 0 B Bᴴ 0):=by
    rw [←he]
    ext i j
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,e.injective.eq_iff]
  have hd:((1+((t:ℂ)*Complex.I)•M).submatrix e e).det=(1+((t:ℂ)*Complex.I)•M).det:=
    Matrix.det_submatrix_equiv_self e _
  rw [←hd,hshift]
  exact block_det_pos B t
theorem bipartite_det_norm_eq_re (M:Matrix X X ℂ) (hM:M.IsHermitian) (color:X→Bool)
    (hz:∀ i j,color i=color j→M i j=0) (t:ℝ):
    ‖(1+((t:ℂ)*Complex.I)•M).det‖=((1+((t:ℂ)*Complex.I)•M).det).re:=by
  have h:=bipartite_det_pos M hM color hz t
  have hr:=Complex.pos_iff.mp h
  have he:((1+((t:ℂ)*Complex.I)•M).det)=((((1+((t:ℂ)*Complex.I)•M).det).re):ℂ):=by
    apply Complex.ext <;> simp [hr.2]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  simp
end HuckelBipartiteDet61
end

noncomputable section
namespace HuckelThreeHex60
def loss (z:ℂ):ℝ:=1-z.re
lemma loss_nonneg (z:ℂ) (hz:‖z‖=1):0≤ loss z:=by
  unfold loss
  linarith [Complex.re_le_norm z]
lemma loss_norm (z:ℂ) (hz:‖z‖=1):
    ‖1-z‖^2=2*loss z:=by
  have H:=Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at H
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.sub_re,Complex.sub_im,loss]
  nlinarith only [H]
theorem triple_loss (x y z:ℂ) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1):
    loss (x*y*z)≤3*(loss x+loss y+loss z):=by
  have hxyz:‖x*y*z‖=1:=by simp [norm_mul,hx,hy,hz]
  have he:1-x*y*z=(1-x)+x*(1-y)+x*y*(1-z):=by ring
  have H:‖1-x*y*z‖≤‖1-x‖+‖1-y‖+‖1-z‖:=by
    rw [he]
    calc _ ≤ ‖(1-x)+x*(1-y)‖+‖x*y*(1-z)‖:=norm_add_le _ _
      _ ≤ (‖1-x‖+‖x*(1-y)‖)+‖x*y*(1-z)‖:=add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by simp [norm_mul,hx,hy]
  have Hsq:=pow_le_pow_left₀ (norm_nonneg _) H 2
  have Hcs:(‖1-x‖+‖1-y‖+‖1-z‖)^2≤3*(‖1-x‖^2+‖1-y‖^2+‖1-z‖^2):=by
    nlinarith [sq_nonneg (‖1-x‖-‖1-y‖),sq_nonneg (‖1-x‖-‖1-z‖),sq_nonneg (‖1-y‖-‖1-z‖)]
  have HH:=Hsq.trans Hcs
  rw [loss_norm _ hxyz,loss_norm _ hx,loss_norm _ hy,loss_norm _ hz] at HH
  linarith
def P (t:ℝ) (x y z:ℂ):ℝ:=
  1+15*t^2+84*t^4+
  (220+2*(x.re+y.re+z.re))*t^6+
  (273+12*(x.re+y.re+z.re))*t^8+
  (141+20*(x.re+y.re+z.re)+2*((x*y).re+(x*z).re+(y*z).re))*t^10+
  (20+8*(x.re+y.re+z.re)+4*((x*y).re+(x*z).re+(y*z).re)-2*(x*y*z).re)*t^12
theorem three_polynomial_max (t:ℝ) (x y z:ℂ)
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1):
    P t x y z≤ P t 1 1 1:=by
  let S:=loss x+loss y+loss z
  let T:=loss (x*y)+loss (x*z)+loss (y*z)
  have hs:0≤ S:=by dsimp [S]; positivity [loss_nonneg x hx,loss_nonneg y hy,loss_nonneg z hz]
  have ht:0≤ T:=by
    dsimp [T]
    exact add_nonneg (add_nonneg (loss_nonneg _ (by simp [norm_mul,hx,hy])) (loss_nonneg _ (by simp [norm_mul,hx,hz]))) (loss_nonneg _ (by simp [norm_mul,hy,hz]))
  have h12:0≤8*S+4*T-2*loss (x*y*z):=by linarith [triple_loss x y z hx hy hz]
  have H:
      P t 1 1 1-P t x y z =
       2*S*t^6+12*S*t^8+(20*S+2*T)*t^10+(8*S+4*T-2*loss (x*y*z))*t^12:=by
    unfold P S T loss
    simp
    ring
  apply sub_nonneg.mp
  rw [H]
  positivity
end HuckelThreeHex60
end

noncomputable section
open scoped BigOperators
open HuckelThreeHex60
namespace HuckelFluxCertificate61
theorem norm_prod_sub_le {I:Type*} (s:Finset I) (z:I→ℂ)
    (h:∀ i∈s,‖z i‖=1):
    ‖1-∏ i∈s,z i‖≤∑ i∈s,‖1-z i‖:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    have H1:=h a (Finset.mem_insert_self ..)
    have H2:=ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    have he:1-z a*(∏ i∈s,z i)=(1-z a)+z a*(1-∏ i∈s,z i):=by ring
    rw [he]
    calc _ ≤ ‖1-z a‖+‖z a*(1-∏ i∈s,z i)‖:=norm_add_le _ _
      _ = ‖1-z a‖+‖1-∏ i∈s,z i‖:=by simp [H1]
      _ ≤ _ :=add_le_add le_rfl H2
theorem loss_prod {I:Type*} (s:Finset I) (z:I→ℂ)
    (h:∀ i∈s,‖z i‖=1):
    loss (∏ i∈s,z i)≤(s.card:ℝ)*∑ i∈s,loss (z i):=by
  have hprod:‖∏ i∈s,z i‖=1:=by rw [norm_prod];exact Finset.prod_eq_one h
  have H:=pow_le_pow_left₀ (norm_nonneg _) (norm_prod_sub_le s z h) 2
  have Hcs:(∑ i∈s,‖1-z i‖)^2≤(s.card:ℝ)*∑ i∈s,‖1-z i‖^2:=by
    have H0:=Finset.sum_mul_sq_le_sq_mul_sq s (fun _=>(1:ℝ)) (fun i=>‖1-z i‖)
    simpa using H0
  have HH:=H.trans Hcs
  rw [loss_norm _ hprod] at HH
  have he:(∑ i∈s,‖1-z i‖^2)=2*∑ i∈s,loss (z i):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi=>loss_norm _ (h i hi))
  rw [he] at HH
  nlinarith only [HH]
lemma loss_star (z:ℂ):loss (star z)=loss z:=by
  unfold loss
  change 1-((starRingEnd ℂ) z).re=_
  rw [Complex.conj_re]
theorem certified_loss {P N J:Type*} [Fintype P] [Fintype N] [Fintype J]
    [DecidableEq P] [DecidableEq N]
    (pos:P→ℂ) (neg:N→ℂ)
    (hpos:∀ p,‖pos p‖=1)
    (a:P→ℝ) (b:N→ℝ)
    (target:J→N) (grp:J→Finset P) (orient:J→P→Bool)
    (w:J→ℝ) (hw:∀ j,0≤ w j)
    (hprod:∀ j,neg (target j)=∏ p∈grp j,if orient j p then pos p else star (pos p))
    (hrow:∀ n,(∑ j∈Finset.univ.filter (fun j=>target j=n),w j)=b n)
    (hcap:∀ p,(∑ j∈Finset.univ.filter (fun j=>p∈grp j),w j*((grp j).card:ℝ))≤ a p):
    (∑ n,b n*loss (neg n))≤∑ p,a p*loss (pos p):=by
  classical
  have hb (j:J):loss (neg (target j))≤((grp j).card:ℝ)*∑ p∈grp j,loss (pos p):=by
    rw [hprod j]
    have H:=loss_prod (grp j) (fun p=>if orient j p then pos p else star (pos p))
      (fun p _=>by split_ifs <;> simp [hpos])
    have he (p:P): loss (if orient j p then pos p else star (pos p))=loss (pos p):=by
      split_ifs
      · rfl
      · exact loss_star _
    simpa only [he] using H
  have HA:(∑ n,b n*loss (neg n))=∑ j,w j*loss (neg (target j)):=by
    simp_rw [←hrow,Finset.sum_mul,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [Finset.sum_ite_eq',Finset.mem_univ]
  have HB:(∑ j,w j*((grp j).card:ℝ)*(∑ p∈grp j,loss (pos p)))=
      ∑ p,(∑ j∈Finset.univ.filter (fun j=>p∈grp j),w j*((grp j).card:ℝ))*loss (pos p):=by
    simp_rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_filter]
    congr 1
    ext p
    simp
  rw [HA]
  calc _ ≤ ∑ j,w j*((grp j).card:ℝ)*(∑ p∈grp j,loss (pos p)):=by
        apply Finset.sum_le_sum
        intro j _
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb j) (hw j)
    _ = _:=HB
    _ ≤ _:=Finset.sum_le_sum (fun p _=>mul_le_mul_of_nonneg_right (hcap p) (loss_nonneg _ (hpos p)))
end HuckelFluxCertificate61
end

noncomputable section
open scoped BigOperators
open Matrix Equiv HuckelCycleDet59 HuckelThreeHex60 HuckelBipartiteDet61
namespace HuckelFourier61
variable {X:Type*} [Fintype X] [DecidableEq X]
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def weighted (E:X→X→Prop) (z:X→X→ℂ):Matrix X X ℂ :=
  fun i j=>if E i j then z i j else 0
def monomial (z:X→X→ℂ) (σ:Perm X):ℂ:=∏ i∈σ.support,z (σ i) i
def csign (σ:Perm X):ℝ:=((↑(Perm.sign σ):ℤ):ℝ)*(-1)^(σ.support.card/2)
theorem even_support_of_flip (E:X→X→Prop) (color:X→Bool)
    (flip:∀ i j,E i j→color i≠color j) (σ:Perm X) (hs:good E σ):
    σ.support.card%2=0:=by
  classical
  let T:=σ.support.filter (fun i=>color i=true)
  let F:=σ.support.filter (fun i=>¬color i=true)
  have hs0 (i:X):σ i∈σ.support↔i∈σ.support:=by
    simp only [Perm.mem_support,σ.injective.ne_iff]
  have he:T.image σ=F:=by
    ext j
    simp only [T,F,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨i,⟨hi,hci⟩,rfl⟩
      exact ⟨(hs0 i).mpr hi,fun h=>flip _ _ (hs i (Perm.mem_support.mp hi)) (h.trans hci.symm)⟩
    · rintro ⟨hj,hcj⟩
      let i:=σ.symm j
      have hej:σ i=j:=σ.apply_symm_apply j
      have hi:i∈σ.support:=(hs0 i).mp (hej ▸ hj)
      have hcolor:color i=true:=by
        by_contra! h
        have H1:color i=false:=Bool.eq_false_iff.mpr h
        have H2:color j=false:=Bool.eq_false_iff.mpr hcj
        exact flip _ _ (hs i (Perm.mem_support.mp hi)) (by rw [hej,H1,H2])
      exact ⟨i,⟨hi,hcolor⟩,hej⟩
  have hcards:T.card=F.card:=by rw [←he,Finset.card_image_of_injective _ σ.injective]
  have hsum:T.card+F.card=σ.support.card:=Finset.card_filter_add_card_filter_not (s:=σ.support) (fun i=>color i=true)
  omega
lemma shift_prod_phase (E:X→X→Prop) (hirr:∀ i,¬E i i)
    (z:X→X→ℂ) (σ:Perm X) (c:ℂ):
    (∏ i,(1+c•weighted E z:Matrix X X ℂ) (σ i) i)=
      if good E σ then c^σ.support.card*monomial z σ else 0:=by
  classical
  have diag (i:X):(1+c•weighted E z:Matrix X X ℂ) i i=1:=by simp [weighted,hirr i]
  have off (i j:X) (hne:i≠j):
      (1+c•weighted E z:Matrix X X ℂ) i j=if E i j then c*z i j else 0:=by
    simp [weighted,hne,Matrix.smul_apply,smul_eq_mul]
  by_cases hg:good E σ
  · rw [if_pos hg]
    rw [←Finset.prod_subset (Finset.subset_univ σ.support) (f:=fun i=>(1+c•weighted E z:Matrix X X ℂ) (σ i) i)]
    · unfold monomial
      rw [←Finset.prod_const,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have hne:=Perm.mem_support.mp hi
      rw [off _ _ hne,if_pos (hg i hne)]
    · intro i _ hi
      rw [Perm.notMem_support.mp hi,diag]
  · rw [if_neg hg]
    unfold good at hg
    push Not at hg
    obtain ⟨i,hne,hno⟩:=hg
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [off _ _ hne,if_neg hno]
lemma signed_phase (σ:Perm X) (h:σ.support.card%2=0) (t:ℝ) (z:ℂ):
    (((↑(Perm.sign σ):ℤ):ℂ)*((t:ℂ)*Complex.I)^σ.support.card*z).re=
      csign σ*t^σ.support.card*z.re:=by
  have he:σ.support.card=2*(σ.support.card/2):=by omega
  have HI:Complex.I^σ.support.card=(-1:ℂ)^(σ.support.card/2):=by
    conv_lhs=>rw [he]
    rw [pow_mul,Complex.I_sq]
  rw [mul_pow,HI]
  have hc:((↑(Perm.sign σ):ℤ):ℂ)*(t:ℂ)^σ.support.card*(-1:ℂ)^(σ.support.card/2)=
      ((csign σ*t^σ.support.card:ℝ):ℂ):=by
    unfold csign
    push_cast
    ring
  rw [←mul_assoc (((↑(Perm.sign σ):ℤ):ℂ)) ((t:ℂ)^σ.support.card) ((-1:ℂ)^(σ.support.card/2)),hc,Complex.re_ofReal_mul]
theorem det_re_difference (E:X→X→Prop) (hirr:∀ i,¬E i i)
    (color:X→Bool) (flip:∀ i j,E i j→color i≠color j)
    (z:X→X→ℂ) (t:ℝ):
    ((1+((t:ℂ)*Complex.I)•adj E).det).re-
      ((1+((t:ℂ)*Complex.I)•weighted E z).det).re=
    ∑ σ:Perm X,if good E σ then csign σ*t^σ.support.card*loss (monomial z σ) else 0:=by
  classical
  have he:adj E=weighted E (fun _ _=>1):=rfl
  rw [he,Matrix.det_apply',Matrix.det_apply',Complex.re_sum,Complex.re_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [shift_prod_phase E hirr _ _,shift_prod_phase E hirr _ _]
  split_ifs with hs
  · have heven:=even_support_of_flip E color flip σ hs
    have hm:monomial (fun _ _=>1) σ=1:=by simp [monomial]
    rw [hm,mul_one]
    have h1:=signed_phase σ heven t 1
    rw [mul_one,Complex.one_re,mul_one] at h1
    rw [h1,←mul_assoc,signed_phase σ heven t]
    unfold loss
    ring
  · simp
theorem coefficient_implies_energy (E:X→X→Prop) (hirr:∀ i,¬E i i)
    (color:X→Bool) (flip:∀ i j,E i j→color i≠color j)
    (z:X→X→ℂ) (hA:(adj E).IsHermitian) (hM:(weighted E z).IsHermitian)
    (hcoef:∀ k:ℕ,0≤∑ σ∈Finset.univ.filter (fun σ:Perm X=>good E σ∧σ.support.card=k),
        csign σ*loss (monomial z σ)):
    HuckelMatrixEnergy59.energy (weighted E z)≤ HuckelMatrixEnergy59.energy (adj E):=by
  classical
  apply HuckelMatrixEnergy59.energy_le_of_det_shift _ _ hM hA
  intro t ht
  have hzA (i j:X) (h:color i=color j):adj E i j=0:=if_neg (fun he=>flip i j he h)
  have hzM (i j:X) (h:color i=color j):weighted E z i j=0:=if_neg (fun he=>flip i j he h)
  rw [bipartite_det_norm_eq_re _ hM color hzM,bipartite_det_norm_eq_re _ hA color hzA]
  apply sub_nonneg.mp
  rw [det_re_difference E hirr color flip,←Finset.sum_filter]
  let S:=Finset.univ.filter (good E)
  change 0≤∑ σ∈S,csign σ*t^σ.support.card*loss (monomial z σ)
  have hm:∀ σ∈S,σ.support.card∈Finset.range (Fintype.card X+1):=by
    intro σ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_nonneg
  intro k hk
  have he: S.filter (fun σ=>σ.support.card=k)=
      Finset.univ.filter (fun σ:Perm X=>good E σ∧σ.support.card=k):=by
    ext σ;simp [S,and_assoc]
  rw [he]
  calc 0≤ t^k*(∑ σ∈Finset.univ.filter (fun σ:Perm X=>good E σ∧σ.support.card=k),
        csign σ*loss (monomial z σ)):=mul_nonneg (pow_nonneg ht.le _) (hcoef k)
    _ = _:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2.2]
      ring
end HuckelFourier61
end

noncomputable section
open scoped BigOperators
open Matrix Equiv HuckelCycleDet59 HuckelFourier61 HuckelThreeHex60
namespace HuckelGramLoss73
variable {X:Type*} [Fintype X] [DecidableEq X]
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def gram (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ):Matrix X X ℂ:=
  fun i j=>if i=j then (d i:ℂ) else if E i j then z i j else 0
def fixedWeight (d:X→ℝ) (σ:Perm X) (y:ℝ):ℝ:=∏ i∈σ.supportᶜ, (1+y*d i)
def pSign (σ:Perm X):ℝ:=((↑(Perm.sign σ):ℤ):ℝ)
theorem gram_prod (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ) (σ:Perm X) (y:ℝ):
    (∏ i,(1+(y:ℂ)•gram E d z:Matrix X X ℂ) (σ i) i)=
    if good E σ then ((y^σ.support.card*fixedWeight d σ y:ℝ):ℂ)*monomial z σ else 0:=by
  classical
  have diag (i:X):(1+(y:ℂ)•gram E d z:Matrix X X ℂ) i i=((1+y*d i:ℝ):ℂ):=by simp [gram,Matrix.smul_apply,smul_eq_mul]
  have off (i j:X) (hne:i≠j):(1+(y:ℂ)•gram E d z:Matrix X X ℂ) i j=if E i j then (y:ℂ)*z i j else 0:=by
    simp [gram,hne,Matrix.smul_apply,smul_eq_mul]
  by_cases hg:good E σ
  · rw [if_pos hg,←Finset.prod_mul_prod_compl σ.support]
    have h1:(∏ i∈σ.support,(1+(y:ℂ)•gram E d z:Matrix X X ℂ) (σ i) i)=(y:ℂ)^σ.support.card*monomial z σ:=by
      unfold monomial
      rw [←Finset.prod_const,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have hn:=Perm.mem_support.mp hi
      rw [off _ _ hn,if_pos (hg i hn)]
    have h2:(∏ i∈σ.supportᶜ,(1+(y:ℂ)•gram E d z:Matrix X X ℂ) (σ i) i)=(fixedWeight d σ y:ℂ):=by
      unfold fixedWeight
      push_cast
      apply Finset.prod_congr rfl
      intro i hi
      rw [Perm.notMem_support.mp (Finset.mem_compl.mp hi),diag]
      push_cast
      rfl
    rw [h1,h2]
    push_cast
    ring
  · rw [if_neg hg]
    unfold good at hg
    push Not at hg
    obtain ⟨i,hn,he⟩:=hg
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [off _ _ hn,if_neg he]
theorem gram_det_difference (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ) (y:ℝ):
    ((1+(y:ℂ)•gram E d (fun _ _=>1)).det).re-((1+(y:ℂ)•gram E d z).det).re=
    ∑ σ:Perm X,if good E σ then pSign σ*y^σ.support.card*fixedWeight d σ y*loss (monomial z σ) else 0:=by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',Complex.re_sum,Complex.re_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [gram_prod E d _ σ,gram_prod E d _ σ]
  split_ifs with hg
  · have hm:monomial (fun _ _=>1) σ=1:=by simp [monomial]
    rw [hm,mul_one,←mul_assoc]
    have hcast:((↑(Perm.sign σ):ℤ):ℂ)*((y^σ.support.card*fixedWeight d σ y:ℝ):ℂ)=((pSign σ*(y^σ.support.card*fixedWeight d σ y):ℝ):ℂ):=by
      unfold pSign
      push_cast
      ring
    rw [hcast,Complex.ofReal_re,Complex.re_ofReal_mul]
    unfold loss
    ring
  · simp
def fixedCoeff (d:X→ℝ) (σ:Perm X) (k:ℕ):ℝ:=
  ∑ T∈((σ.supportᶜ).powerset).filter (fun T=>σ.support.card+T.card=k),∏ i∈T,d i
lemma fixedWeight_eval (d:X→ℝ) (σ:Perm X) (y:ℝ):
    y^σ.support.card*fixedWeight d σ y=∑ k∈Finset.range (Fintype.card X+1),y^k*fixedCoeff d σ k:=by
  classical
  unfold fixedWeight fixedCoeff
  rw [Finset.prod_one_add,Finset.mul_sum]
  have hT:∀ T∈(σ.supportᶜ).powerset,σ.support.card+T.card∈Finset.range (Fintype.card X+1):=by
    intro T hT
    have he: T.card≤σ.supportᶜ.card:=Finset.card_le_card (Finset.mem_powerset.mp hT)
    have hs:σ.supportᶜ.card+σ.support.card=Fintype.card X:=by
      simpa [Finset.compl_eq_univ_sdiff] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ σ.support)
    exact Finset.mem_range.mpr (by omega)
  conv_lhs=>rw [←Finset.sum_fiberwise_of_maps_to hT]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_mul_distrib,Finset.prod_const,←mul_assoc,←pow_add,(Finset.mem_filter.mp hT).2]
def lossCoeff (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ) (k:ℕ):ℝ:=
  ∑ σ∈Finset.univ.filter (good E),pSign σ*fixedCoeff d σ k*loss (monomial z σ)
theorem gram_coeff_implies_det (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ)
    (y:ℝ) (hy:0≤ y) (hc:∀ k,0≤ lossCoeff E d z k):
    ((1+(y:ℂ)•gram E d z).det).re≤((1+(y:ℂ)•gram E d (fun _ _=>1)).det).re:=by
  classical
  apply sub_nonneg.mp
  rw [gram_det_difference,←Finset.sum_filter]
  let S:=Finset.univ.filter (good E)
  calc 0≤∑ k∈Finset.range (Fintype.card X+1),y^k*lossCoeff E d z k:=
    Finset.sum_nonneg (fun k _=>mul_nonneg (pow_nonneg hy _) (hc k))
    _=∑ σ∈S,pSign σ*y^σ.support.card*fixedWeight d σ y*loss (monomial z σ):=by
      unfold lossCoeff
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [mul_assoc (pSign σ) (y^σ.support.card),fixedWeight_eval]
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
lemma fixedCoeff_above (d:X→ℝ) (σ:Perm X) (k:ℕ) (hk:Fintype.card X<k):fixedCoeff d σ k=0:=by
  unfold fixedCoeff
  apply Finset.sum_eq_zero
  intro T hT
  have h1:T.card≤σ.supportᶜ.card:=Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
  have h2:σ.supportᶜ.card+σ.support.card=Fintype.card X:=by
    simpa [Finset.compl_eq_univ_sdiff] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ σ.support)
  have h3:σ.support.card+T.card=k:=(Finset.mem_filter.mp hT).2
  omega
lemma lossCoeff_above (E:X→X→Prop) (d:X→ℝ) (z:X→X→ℂ) (k:ℕ) (hk:Fintype.card X<k):lossCoeff E d z k=0:=by
  unfold lossCoeff
  simp [fixedCoeff_above d _ k hk]
end HuckelGramLoss73
end

noncomputable section
open scoped BigOperators
namespace HuckelAssignmentEnum68
variable {A:Type*} [DecidableEq A]
abbrev Row (A:Type*):=A×List A
def changeCost (u v:A):ℕ:=if u=v then 0 else 1
def enumeration : List (Row A)→Finset A→ℕ→List (List A)
  | [],_,need=>if need=0 then [[]] else []
  | (i,opts)::rows,used,need=>
    if need>rows.length+1 then []
    else (opts.filter (fun x=>decide (x∉used))).flatMap (fun x=>
      (enumeration rows (insert x used) (need-changeCost i x)).map (List.cons x))
def moved : List (Row A)→List A→ℕ
  | (i,_)::rows,x::xs=>changeCost i x + moved rows xs
  | _,_=>0
def valid : List (Row A)→Finset A→List A→Prop
  | [],_,xs=>xs=[]
  | (i,opts)::rows,used,[]=>False
  | (i,opts)::rows,used,x::xs=>x∈opts∧x∉used∧valid rows (insert x used) xs
lemma valid_length (rows:List (Row A)) (used:Finset A) (xs:List A) (h:valid rows used xs):xs.length=rows.length:=by
  induction rows generalizing used xs with
  | nil=>simp [valid] at h;subst xs;rfl
  | cons row rows ih=>
    cases row with
    | mk i opts=>
      cases xs with
      | nil=>simp [valid] at h
      | cons x xs=>
        simp only [valid] at h
        simp [ih _ _ h.2.2]
lemma moved_le_length (rows:List (Row A)) (xs:List A):moved rows xs≤ rows.length:=by
  induction rows generalizing xs with
  | nil=>simp [moved]
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    cases xs with
    | nil=>simp [moved]
    | cons x xs=>
      have h:=ih xs
      have h1:changeCost i x≤1:=by unfold changeCost;split_ifs <;> omega
      simp only [moved,List.length_cons];omega
theorem mem_enum (rows:List (Row A)) (used:Finset A) (need:ℕ) (xs:List A):
    xs∈enumeration rows used need↔valid rows used xs∧need≤ moved rows xs:=by
  induction rows generalizing used need xs with
  | nil=>
    cases xs <;> by_cases h:need=0 <;> simp [enumeration,valid,moved,h]
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    by_cases h:need>rows.length+1
    · have hh:=moved_le_length ((i,opts)::rows) xs
      simp only [List.length_cons] at hh
      simp [enumeration,h,show ¬need≤ moved ((i,opts)::rows) xs by omega]
    · rw [enumeration,if_neg h]
      cases xs with
      | nil=>simp [valid]
      | cons x xs=>
        simp only [List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map,valid,moved]
        constructor
        · rintro ⟨y,⟨hy,hused⟩,ys,hys,he⟩
          obtain ⟨rfl,rfl⟩:=List.cons.inj he
          obtain ⟨hv,hneed⟩:=(ih _ _ _).mp hys
          exact ⟨⟨hy,hused,hv⟩,by omega⟩
        · rintro ⟨⟨hx,hused,hv⟩,hneed⟩
          exact ⟨x,⟨hx,hused⟩,xs,(ih _ _ _).mpr ⟨hv,by omega⟩,rfl⟩
lemma valid_disjoint (rows:List (Row A)) (used:Finset A) (xs:List A)
    (h:valid rows used xs):∀ x∈xs,x∉used:=by
  induction rows generalizing used xs with
  | nil=>simp [valid] at h;subst xs;simp
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    cases xs with
    | nil=>simp
    | cons x xs=>
      simp only [valid] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact h.2.1
      · intro hu
        exact ih _ _ h.2.2 y hy (Finset.mem_insert_of_mem hu)
lemma valid_nodup (rows:List (Row A)) (used:Finset A) (xs:List A) (h:valid rows used xs):xs.Nodup:=by
  induction rows generalizing used xs with
  | nil=>simp [valid] at h;subst xs;simp
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    cases xs with
    | nil=>simp
    | cons x xs=>
      simp only [valid] at h
      rw [List.nodup_cons]
      exact ⟨fun hx=>valid_disjoint rows _ _ h.2.2 x hx (Finset.mem_insert_self _ _),ih _ _ h.2.2⟩
theorem enum_nodup (rows:List (Row A)) (used:Finset A) (need:ℕ)
    (hn:∀ p∈rows,p.2.Nodup):(enumeration rows used need).Nodup:=by
  induction rows generalizing used need with
  | nil=>by_cases h:need=0 <;> simp [enumeration,h]
  | cons p rows ih=>
    rcases p with ⟨i,opts⟩
    by_cases h:need>rows.length+1
    · simp [enumeration,h]
    · rw [enumeration,if_neg h]
      apply List.nodup_flatMap.mpr
      refine ⟨?_,?_⟩
      · intro x hx
        exact (ih _ _ (fun q hq=>hn _ (by simp [hq]))).map (fun a b h=>(List.cons.inj h).2)
      · have hnod:(opts.filter (fun x=>decide (x∉used))).Nodup:=(hn (i,opts) (by simp)).filter _
        exact hnod.imp (fun {x y} hne l hlx hly=>by
          obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hlx
          obtain ⟨b,hb,he⟩:=List.mem_map.mp hly
          exact hne (List.cons.inj he).1.symm)
end HuckelAssignmentEnum68
end

noncomputable section
open Equiv HuckelAssignmentEnum68 HuckelCycleDet59 HuckelFourier61
open scoped BigOperators
local instance (p:Prop):Decidable p:=Classical.propDecidable p
namespace HuckelAssignmentPerm68
def rows (n:ℕ) (opts:Fin n→List (Fin n)):List (Row (Fin n)):=
  List.ofFn (fun i:Fin n=>(i,opts i))
def seq {n:ℕ} (σ:Perm (Fin n)):List (Fin n):=List.ofFn σ
def permitted {n:ℕ} (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)):Prop:=∀ i,σ i∈opts i
lemma seq_inj {n:ℕ}:Function.Injective (seq (n:=n)):=by
  intro f g h
  apply Perm.ext
  intro i
  exact congrFun (List.ofFn_injective h) i
lemma seq_nd {n:ℕ} (σ:Perm (Fin n)):(seq σ).Nodup:=by
  exact List.nodup_ofFn.mpr σ.injective
lemma valid_get {A:Type*} [DecidableEq A] (rs:List (Row A)) (used:Finset A) (xs:List A)
    (h:valid rs used xs):
    ∀ i (hr:i<rs.length) (hx:i<xs.length),xs[i]∈rs[i].2:=by
  induction rs generalizing used xs with
  | nil=>simp
  | cons row rs ih=>
    rcases row with ⟨a,opts⟩
    cases xs with
    | nil=>simp [valid] at h
    | cons x xs=>
      simp only [valid] at h
      intro i hr hx
      cases i with
      | zero=>exact h.1
      | succ i=>exact ih _ _ h.2.2 i (by simpa using hr) (by simpa using hx)
lemma valid_of_index {A:Type*} [DecidableEq A] (rs:List (Row A)) (used:Finset A) (xs:List A)
    (hl:xs.length=rs.length) (hn:xs.Nodup)
    (hd:∀ x∈xs,x∉used)
    (hc:∀ i (hr:i<rs.length) (hx:i<xs.length),xs[i]∈rs[i].2):valid rs used xs:=by
  induction rs generalizing used xs with
  | nil=>simp at hl;subst xs;rfl
  | cons row rs ih=>
    rcases row with ⟨a,opts⟩
    cases xs with
    | nil=>simp at hl
    | cons x xs=>
      have he:=hc 0 (by simp) (by simp)
      rw [List.nodup_cons] at hn
      refine ⟨he,hd x (by simp),ih _ _ (by simpa using hl) hn.2 ?_ ?_⟩
      · intro y hy
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun h=>hn.1 (h ▸ hy),hd y (by simp [hy])⟩
      · intro i hr hx
        exact hc (i+1) (by simpa using hr) (by simpa using hx)
lemma moved_sum {A:Type*} [DecidableEq A] (rs:List (Row A)) (xs:List A) (hl:xs.length=rs.length):
    moved rs xs=∑ i:Fin rs.length,changeCost rs[i.val].1 (xs[i.val]'(hl.symm ▸ i.isLt)):=by
  induction rs generalizing xs with
  | nil=>simp [moved]
  | cons row rs ih=>
    rcases row with ⟨a,opts⟩
    cases xs with
    | nil=>simp at hl
    | cons x xs=>
      have hlen:xs.length=rs.length:=by simpa using hl
      rw [moved,ih xs hlen]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
lemma moved_seq {n:ℕ} (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)):
    moved (rows n opts) (seq σ)=σ.support.card:=by
  have hl:(seq σ).length=(rows n opts).length:=by simp [rows,seq]
  rw [moved_sum _ _ hl]
  have hh:(rows n opts).length=n:=by simp [rows]
  rw [show σ.support.card=∑ i:Fin n,changeCost i (σ i) by
    rw [Perm.support]
    calc
      _ = ∑ _i ∈ (Finset.univ.filter (fun i:Fin n=>σ i≠i)),(1:ℕ) := by simp
      _ = _ := ?_
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    unfold changeCost
    by_cases h:σ i=i <;> simp [h,Ne.symm]]
  apply Fintype.sum_equiv (finCongr hh)
  intro i
  simp [rows,seq,finCongr,changeCost]
  rfl
lemma valid_seq {n:ℕ} (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)):
    valid (rows n opts) ∅ (seq σ)↔permitted opts σ:=by
  constructor
  · intro h i
    have hh:=valid_get _ _ _ h i.val (by simp [rows]) (by simp [seq])
    simpa [rows,seq] using hh
  · intro h
    apply valid_of_index _ _ _ (by simp [seq,rows]) (seq_nd σ) (by simp)
    intro i hr hx
    have hi:i<n:=by simpa [rows] using hr
    simpa [seq,rows] using h ⟨i,hi⟩
theorem mem_perm_enum {n:ℕ} (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)) (need:ℕ):
    seq σ∈enumeration (rows n opts) ∅ need↔permitted opts σ∧need≤σ.support.card:=by
  rw [mem_enum,valid_seq,moved_seq]
lemma enum_perm_exists {n:ℕ} (opts:Fin n→List (Fin n)) (need:ℕ) (l:List (Fin n))
    (hl:l∈enumeration (rows n opts) ∅ need):∃ σ:Perm (Fin n),seq σ=l:=by
  obtain ⟨hv,hm⟩:=(mem_enum _ _ _ _).mp hl
  have hlen:l.length=n:=by simpa [rows] using valid_length _ _ _ hv
  have hn:l.Nodup:=valid_nodup _ _ _ hv
  let f:Fin n→Fin n:=fun i=>l.get (Fin.cast hlen.symm i)
  have hf:Function.Injective f:=fun i j h=>Fin.ext (congrArg (fun x:Fin l.length=>x.val) (List.nodup_iff_injective_get.mp hn h))
  let σ:=Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  refine ⟨σ,?_⟩
  apply List.ext_getElem
  · simp [seq,hlen]
  · intro i h1 h2
    simp [seq,σ,f]
theorem enum_sum {n:ℕ} (opts:Fin n→List (Fin n)) (need:ℕ) {R:Type*} [AddCommMonoid R]
    (hn:∀ i,(opts i).Nodup) (f:List (Fin n)→R):
    ∑ σ∈Finset.univ.filter (fun σ:Perm (Fin n)=>permitted opts σ∧need≤σ.support.card),f (seq σ)=
      ((enumeration (rows n opts) ∅ need).map f).sum:=by
  classical
  have hnd:=enum_nodup (rows n opts) ∅ need (by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hn i)
  rw [←List.sum_toFinset _ hnd]
  let S:Finset (Perm (Fin n)):=Finset.univ.filter (fun σ=>permitted opts σ∧need≤σ.support.card)
  have he:S.image seq=(enumeration (rows n opts) ∅ need).toFinset:=by
    ext l
    constructor
    · rintro hl
      obtain ⟨σ,hσ,rfl⟩:=Finset.mem_image.mp hl
      exact List.mem_toFinset.mpr ((mem_perm_enum opts σ need).mpr (Finset.mem_filter.mp hσ).2)
    · intro hl
      have hl':=List.mem_toFinset.mp hl
      obtain ⟨σ,hσ⟩:=enum_perm_exists opts need l hl'
      exact Finset.mem_image.mpr ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_perm_enum opts σ need).mp (hσ.symm ▸ hl')⟩,hσ⟩
  rw [←he,Finset.sum_image]
  intro a ha b hb h
  exact seq_inj h
end HuckelAssignmentPerm68
end

noncomputable section
open scoped BigOperators
open Equiv HuckelFourier61 HuckelCycleDet59
namespace HuckelEdgePhase68
variable {n:ℕ}
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def edgeSet (E:Fin n→Fin n→Prop):Finset (Fin n×Fin n):=
  (Finset.univ:Finset (Fin n×Fin n)).filter (fun e=>e.1<e.2∧E e.1 e.2)
def exponent (p:Perm (Fin n)) (e:Fin n×Fin n):ℤ:=
  (if p e.2=e.1 then 1 else 0)-(if p e.1=e.2 then 1 else 0)
def angle (θ:Fin n→Fin n→ℝ) (p:Perm (Fin n)):ℝ:=∑ i∈p.support,θ (p i) i
lemma monomial_angle (θ:Fin n→Fin n→ℝ) (p:Perm (Fin n)):
    monomial (fun i j=>Complex.exp (Complex.I*θ i j)) p=Complex.exp (Complex.I*angle θ p):=by
  unfold monomial angle
  rw [←Complex.exp_sum,Complex.ofReal_sum,Finset.mul_sum]
lemma split_lt_gt (θ:Fin n→Fin n→ℝ) (p:Perm (Fin n)):
    angle θ p=(∑ i∈p.support.filter (fun i=>p i < i),θ (p i) i)+(∑ i∈p.support.filter (fun i=>i < p i),θ (p i) i):=by
  unfold angle
  rw [←Finset.sum_union]
  · congr 1
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h=> (lt_or_gt_of_ne (Perm.mem_support.mp h)).elim (fun hx=>Or.inl ⟨h,hx⟩) (fun hx=>Or.inr ⟨h,hx⟩),fun h=>h.elim And.left And.left⟩
  · apply Finset.disjoint_left.mpr
    intro i h1 h2
    exact (lt_asymm (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
lemma edge_down (E:Fin n→Fin n→Prop) (p:Perm (Fin n)) (hg:good E p) (θ:Fin n→Fin n→ℝ):
    (∑ i∈p.support.filter (fun i=>p i < i),θ (p i) i)=
      ∑ e∈(edgeSet E).filter (fun e=>p e.2=e.1),θ e.1 e.2:=by
  apply Finset.sum_bij (fun i hi=>(p i,i))
  · intro i hi
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hg _ (Perm.mem_support.mp ha)⟩,rfl⟩
  · intro i hi j hj he
    exact congrArg Prod.snd he
  · rintro ⟨u,v⟩ he
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp he
    obtain ⟨_,hlt,hE⟩:=Finset.mem_filter.mp ha
    refine ⟨v,Finset.mem_filter.mpr ⟨Perm.mem_support.mpr (by rw [hb];exact ne_of_lt hlt),by simpa [hb] using hlt⟩,?_⟩
    exact Prod.ext hb rfl
  · intro i hi;rfl
lemma edge_up (E:Fin n→Fin n→Prop) (symm:∀ u v,E u v→E v u) (p:Perm (Fin n)) (hg:good E p)
    (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v):
    (∑ i∈p.support.filter (fun i=>i < p i),θ (p i) i)=
      ∑ e∈(edgeSet E).filter (fun e=>p e.1=e.2),-θ e.1 e.2:=by
  apply Finset.sum_bij (fun i hi=>(i,p i))
  · intro i hi
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,symm _ _ (hg _ (Perm.mem_support.mp ha))⟩,rfl⟩
  · intro i hi j hj he
    exact congrArg Prod.fst he
  · rintro ⟨u,v⟩ he
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp he
    obtain ⟨_,hlt,hE⟩:=Finset.mem_filter.mp ha
    refine ⟨u,Finset.mem_filter.mpr ⟨Perm.mem_support.mpr (by rw [hb];exact ne_of_gt hlt),by simpa [hb] using hlt⟩,?_⟩
    exact Prod.ext rfl hb
  · intro i hi;exact hs _ _
theorem angle_edges (E:Fin n→Fin n→Prop) (symm:∀ u v,E u v→E v u) (p:Perm (Fin n)) (hg:good E p)
    (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v):
    angle θ p=∑ e∈edgeSet E,(exponent p e:ℝ)*θ e.1 e.2:=by
  rw [split_lt_gt,edge_down E p hg,edge_up E symm p hg θ hs,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  unfold exponent
  split_ifs <;> norm_num <;> ring
def vecPhase (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:List ℤ):ℂ:=
  Complex.exp (Complex.I*((es.zip w).map (fun e=>(e.2:ℝ)*θ e.1.1 e.1.2)).sum)
theorem monomial_vec (E:Fin n→Fin n→Prop) (symm:∀ u v,E u v→E v u) (p:Perm (Fin n)) (hg:good E p)
    (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (es:List (Fin n×Fin n)) (he:es.toFinset=edgeSet E) (hn:es.Nodup):
    monomial (fun i j=>Complex.exp (Complex.I*θ i j)) p=vecPhase θ es (es.map (exponent p)):=by
  rw [monomial_angle,angle_edges E symm p hg θ hs,←he,vecPhase]
  have hzip:∀ l:List (Fin n×Fin n),l.zip (l.map (exponent p))=l.map (fun e=>(e,exponent p e)):=by
    intro l;induction l with
    | nil=>rfl
    | cons a l ih=>simp [ih]
  rw [hzip,List.map_map]
  have hsum:(∑ e∈es.toFinset,(exponent p e:ℝ)*θ e.1 e.2)= (es.map (fun e=>(exponent p e:ℝ)*θ e.1 e.2)).sum:=List.sum_toFinset _ hn
  rw [hsum]
  rfl
lemma vecPhase_unit (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:List ℤ):‖vecPhase θ es w‖=1:=by
  simp [vecPhase,Complex.norm_exp,Complex.mul_re]
end HuckelEdgePhase68
end

noncomputable section
open scoped BigOperators
open HuckelThreeHex60 HuckelFluxCertificate61
namespace HuckelCoefficientTable68
variable {W:Type*} [DecidableEq W]
abbrev Table (W:Type*):=List (W×ℤ)
def eval (f:W→ℝ) (l:Table W):ℝ:=(l.map (fun p=>(p.2:ℝ)*f p.1)).sum
def add (w:W) (c:ℤ):Table W→Table W
  | []=>[(w,c)]
  | (v,d)::l=>if w=v then (v,d+c)::l else (v,d)::add w c l
def aggregate (l:Table W):Table W:=l.foldl (fun t p=>add p.1 p.2 t) []
lemma eval_add (f:W→ℝ) (w:W) (c:ℤ) (l:Table W):
    eval f (add w c l)=eval f l+(c:ℝ)*f w:=by
  induction l with
  | nil=>simp [eval,add]
  | cons p l ih=>
    rcases p with ⟨v,d⟩
    by_cases he:w=v
    · subst w
      simp [eval,add]
      ring
    · simp only [add,he,if_false]
      change (d:ℝ)*f v+eval f (add w c l)=(d:ℝ)*f v+eval f l+(c:ℝ)*f w
      rw [ih];ring
lemma eval_fold (f:W→ℝ) (xs t:Table W):
    eval f (xs.foldl (fun t p=>add p.1 p.2 t) t)=eval f t+eval f xs:=by
  induction xs generalizing t with
  | nil=>simp [eval]
  | cons p xs ih=>
    rw [List.foldl_cons,ih,eval_add]
    change eval f t+(p.2:ℝ)*f p.1+eval f xs=eval f t+((p.2:ℝ)*f p.1+eval f xs)
    ring
theorem eval_aggregate (f:W→ℝ) (xs:Table W):eval f (aggregate xs)=eval f xs:=by
  rw [aggregate,eval_fold];simp [eval]
def nonzero (l:Table W):Table W:=l.filter (fun p=>p.2≠0)
lemma eval_nonzero (f:W→ℝ) (l:Table W):eval f (nonzero l)=eval f l:=by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    rcases p with ⟨w,c⟩
    by_cases h:c=0
    · subst c
      simpa [nonzero,eval] using ih
    · have he:nonzero ((w,c)::l)=(w,c)::nonzero l:=by simp [nonzero,h]
      rw [he]
      change (c:ℝ)*f w+eval f (nonzero l)=(c:ℝ)*f w+eval f l
      rw [ih]
abbrev Allocation (W:Type*):=W×W×W×ℕ
def allocRows (a:Allocation W):Table W:=
  [(a.1,-(a.2.2.2:ℤ)),(a.2.1,2*(a.2.2.2:ℤ)),(a.2.2.1,2*(a.2.2.2:ℤ))]
def certificateRows (as:List (Allocation W)) (res:Table W):Table W:=as.flatMap allocRows++res
lemma eval_append (f:W→ℝ) (l r:Table W):eval f (l++r)=eval f l+eval f r:=by simp [eval]
lemma budget_nonneg (z:W→ℂ) (hz:∀ w,‖z w‖=1) (a:Allocation W)
    (he:z a.1=z a.2.1*z a.2.2.1):
    0≤ eval (fun w=>loss (z w)) (allocRows a):=by
  have H:=loss_prod (Finset.univ:Finset (Fin 2)) (![z a.2.1,z a.2.2.1]:Fin 2→ℂ)
    (by intro i _;fin_cases i <;> simp [hz])
  have hh:loss (z a.2.1*z a.2.2.1)≤2*(loss (z a.2.1)+loss (z a.2.2.1)):=by
    simpa [Fin.prod_univ_succ,Fin.sum_univ_succ] using H
  rw [←he] at hh
  have hp:0≤(a.2.2.2:ℝ):=by positivity
  have hm:=mul_nonneg hp (show 0≤2*(loss (z a.2.1)+loss (z a.2.2.1))-loss (z a.1) by linarith)
  simp [eval,allocRows]
  linarith only [hm]
lemma residual_nonneg (z:W→ℂ) (hz:∀ w,‖z w‖=1) (l:Table W) (h:∀ p∈l,0≤ p.2):
    0≤ eval (fun w=>loss (z w)) l:=by
  induction l with
  | nil=>simp [eval]
  | cons p l ih=>
    change 0≤(p.2:ℝ)*loss (z p.1)+eval (fun w=>loss (z w)) l
    exact add_nonneg (mul_nonneg (by exact_mod_cast h p (by simp)) (loss_nonneg _ (hz _))) (ih (fun q hq=>h q (by simp [hq])))
theorem certificate_nonneg (z:W→ℂ) (hz:∀ w,‖z w‖=1) (as:List (Allocation W)) (res:Table W)
    (halloc:∀ a∈as,z a.1=z a.2.1*z a.2.2.1) (hres:∀ p∈res,0≤ p.2):
    0≤ eval (fun w=>loss (z w)) (certificateRows as res):=by
  unfold certificateRows
  rw [eval_append]
  apply add_nonneg _ (residual_nonneg z hz res hres)
  induction as with
  | nil=>simp [eval]
  | cons a as ih=>
    rw [List.flatMap_cons,eval_append]
    exact add_nonneg (budget_nonneg z hz a (halloc a (by simp))) (ih (fun b hb=>halloc b (by simp [hb])))
theorem cert_of_equal (z:W→ℂ) (hz:∀ w,‖z w‖=1) (xs:Table W) (as:List (Allocation W)) (res:Table W)
    (he:nonzero (aggregate xs)=nonzero (aggregate (certificateRows as res)))
    (halloc:∀ a∈as,z a.1=z a.2.1*z a.2.2.1) (hres:∀ p∈res,0≤ p.2):
    0≤ eval (fun w=>loss (z w)) xs:=by
  have hh:=congrArg (eval (fun w=>loss (z w))) he
  rw [eval_nonzero,eval_nonzero,eval_aggregate,eval_aggregate] at hh
  rw [hh]
  exact certificate_nonneg z hz as res halloc hres
end HuckelCoefficientTable68
end

noncomputable section
open HuckelEdgePhase68 HuckelCoefficientTable68 HuckelThreeHex60
namespace HuckelVectorCertificate68
variable {n:ℕ}
def vecAngle (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:List ℤ):ℝ:=
  ((es.zip w).map (fun e=>(e.2:ℝ)*θ e.1.1 e.1.2)).sum
lemma angle_add (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (u v:List ℤ)
    (hu:u.length=es.length) (hv:v.length=es.length):
    vecAngle θ es (List.zipWith (·+·) u v)=vecAngle θ es u+vecAngle θ es v:=by
  induction es generalizing u v with
  | nil=>simp [vecAngle]
  | cons e es ih=>
    cases u with
    | nil=>simp at hu
    | cons a u=>
      cases v with
      | nil=>simp at hv
      | cons b v=>
        have H:=ih u v (by simpa using hu) (by simpa using hv)
        change ((a+b:ℤ):ℝ)*θ e.1 e.2+vecAngle θ es (List.zipWith (·+·) u v)=
          ((a:ℝ)*θ e.1 e.2+vecAngle θ es u)+((b:ℝ)*θ e.1 e.2+vecAngle θ es v)
        rw [H];push_cast;ring
lemma angle_neg (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (u:List ℤ):
    vecAngle θ es (u.map Neg.neg) = -vecAngle θ es u:=by
  induction es generalizing u with
  | nil=>simp [vecAngle]
  | cons e es ih=>
    cases u with
    | nil=>simp [vecAngle]
    | cons a u=>
      change ((-a:ℤ):ℝ)*θ e.1 e.2+vecAngle θ es (u.map Neg.neg)=
        -((a:ℝ)*θ e.1 e.2+vecAngle θ es u)
      rw [ih];push_cast;ring
theorem phase_add (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (u v:List ℤ)
    (hu:u.length=es.length) (hv:v.length=es.length):
    vecPhase θ es (List.zipWith (·+·) u v)=vecPhase θ es u*vecPhase θ es v:=by
  change Complex.exp (Complex.I*vecAngle θ es (List.zipWith (·+·) u v))=
    Complex.exp (Complex.I*vecAngle θ es u)*Complex.exp (Complex.I*vecAngle θ es v)
  rw [angle_add θ es u v hu hv,Complex.ofReal_add,mul_add,Complex.exp_add]
theorem loss_neg (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (u:List ℤ):
    loss (vecPhase θ es (u.map Neg.neg))=loss (vecPhase θ es u):=by
  change 1-(Complex.exp (Complex.I*vecAngle θ es (u.map Neg.neg))).re=
    1-(Complex.exp (Complex.I*vecAngle θ es u)).re
  rw [angle_neg,Complex.ofReal_neg,mul_neg]
  simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg]
end HuckelVectorCertificate68
end

noncomputable section
open scoped BigOperators
open Equiv HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelEdgePhase68 HuckelCoefficientTable68 HuckelVectorCertificate68 HuckelCycleDet59 HuckelFourier61 HuckelThreeHex60
namespace HuckelAssignmentTable68
variable {n:ℕ}
def readAt (xs:List (Fin n)) (i:Fin n):Fin n:=xs[i.val]?.getD i
@[simp] lemma readAt_seq (σ:Perm (Fin n)) (i:Fin n):readAt (seq σ) i=σ i:=by
  unfold readAt seq
  rw [List.getElem?_eq_getElem (by simp)]
  simp
def intsign (xs:List (Fin n)):ℤ:=
  ∏ j:Fin n,∏ i∈Finset.Iio j,if readAt xs i<readAt xs j then 1 else -1
lemma intsign_seq (σ:Perm (Fin n)):intsign (seq σ)=(↑(Perm.sign σ):ℤ):=by
  rw [Perm.sign_eq_prod_prod_Iio]
  simp only [Units.coe_prod,intsign,readAt_seq]
  apply Finset.prod_congr rfl
  intro j hj
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> rfl
def intcoeff (opts:Fin n→List (Fin n)) (xs:List (Fin n)):ℤ:=
  intsign xs*(-1)^(moved (rows n opts) xs/2)
lemma intcoeff_seq (opts:Fin n→List (Fin n)) (σ:Perm (Fin n)):
    (intcoeff opts (seq σ):ℝ)=csign σ:=by
  rw [intcoeff,intsign_seq,moved_seq]
  push_cast
  rfl
def exponents (es:List (Fin n×Fin n)) (xs:List (Fin n)):List ℤ:=
  es.map (fun e=>(if readAt xs e.2=e.1 then 1 else 0)-(if readAt xs e.1=e.2 then 1 else 0))
lemma exponents_seq (es:List (Fin n×Fin n)) (σ:Perm (Fin n)):
    exponents es (seq σ)=es.map (exponent σ):=by
  simp [exponents,exponent]
def canon (w:List ℤ):List ℤ:=if w < w.map Neg.neg then w else w.map Neg.neg
lemma canon_loss (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:List ℤ):
    loss (vecPhase θ es (canon w))=loss (vecPhase θ es w):=by
  unfold canon
  split_ifs
  · rfl
  · exact loss_neg θ es w
def assignments (opts:Fin n→List (Fin n)) (k:ℕ):List (List (Fin n)):=
  (enumeration (rows n opts) ∅ k).filter (fun xs=>moved (rows n opts) xs=k)
def coeffRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (assignments opts k).map (fun xs=>(canon (exponents es xs),intcoeff opts xs))
local instance (p:Prop):Decidable p:=Classical.propDecidable p
lemma map_filter_sum {A:Type*} (p:A→Bool) (f:A→ℝ) (l:List A):
    ((l.filter p).map f).sum=(l.map (fun a=>if p a then f a else 0)).sum:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases h:p a <;> simp [h,ih]
lemma sum_assignments (opts:Fin n→List (Fin n)) (hn:∀ i,(opts i).Nodup) (k:ℕ) (f:List (Fin n)→ℝ):
    ∑ σ∈Finset.univ.filter (fun σ:Perm (Fin n)=>permitted opts σ∧σ.support.card=k),f (seq σ)=
      (((assignments opts k).map f).sum):=by
  rw [assignments,map_filter_sum]
  simp only [decide_eq_true_eq]
  rw [←enum_sum opts k hn (fun xs=>if moved (rows n opts) xs=k then f xs else 0)]
  simp only [moved_seq,←Finset.sum_filter]
  congr 1
  ext σ
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,e⟩;exact ⟨⟨h,by omega⟩,e⟩
  · rintro ⟨⟨h,_⟩,e⟩;exact ⟨h,e⟩
theorem coefficient_eval (E:Fin n→Fin n→Prop) (symm:∀ u v,E u v→E v u)
    (opts:Fin n→List (Fin n)) (hopts:∀ i j,j∈opts i↔j=i∨E j i)
    (hn:∀ i,(opts i).Nodup) (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (es:List (Fin n×Fin n)) (he:es.toFinset=edgeSet E) (hnd:es.Nodup) (k:ℕ):
    ∑ σ∈Finset.univ.filter (fun σ:Perm (Fin n)=>good E σ∧σ.support.card=k),
        csign σ*loss (monomial (fun i j=>Complex.exp (Complex.I*θ i j)) σ)=
      eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  classical
  have hperm (σ:Perm (Fin n)):good E σ↔permitted opts σ:=by
    unfold good permitted
    simp only [hopts]
    exact ⟨fun h i=>(eq_or_ne (σ i) i).elim Or.inl (fun hne=>Or.inr (h i hne)),fun h i hne=>(h i).resolve_left hne⟩
  have hsum:=sum_assignments opts hn k (fun xs=>(intcoeff opts xs:ℝ)*loss (vecPhase θ es (canon (exponents es xs))))
  unfold coeffRows eval
  rw [List.map_map]
  change _ = ((assignments opts k).map (fun xs=>(intcoeff opts xs:ℝ)*loss (vecPhase θ es (canon (exponents es xs))))).sum
  rw [←hsum]
  apply Finset.sum_congr
  · ext σ;simp [hperm]
  · intro σ hσ
    have hg:good E σ:=(hperm σ).mpr (Finset.mem_filter.mp hσ).2.1
    rw [intcoeff_seq,canon_loss,exponents_seq,monomial_vec E symm σ hg θ hs es he hnd]
end HuckelAssignmentTable68
end

section
open scoped BigOperators
open Equiv HuckelGramLoss73 HuckelAssignmentTable68 HuckelAssignmentPerm68
namespace HuckelGramFixed73
variable {A:Type*} [DecidableEq A]
def eSym : List ℕ→ℕ→ℕ
  | _,0=>1
  | [],_+1=>0
  | x::xs,k+1=>eSym xs (k+1)+x*eSym xs k
lemma eSym_list (d:A→ℕ) (l:List A) (hl:l.Nodup) (k:ℕ):
    eSym (l.map d) k=∑ T∈l.toFinset.powersetCard k,∏ a∈T,d a:=by
  induction l generalizing k with
  | nil=>
    cases k with
    | zero=>simp [eSym]
    | succ k=>
      have h:Finset.powersetCard (k+1) (∅:Finset A)=∅:=Finset.powersetCard_eq_empty.mpr (by simp)
      simp [eSym,h]
  | cons a l ih=>
    rw [List.nodup_cons] at hl
    cases k with
    | zero=>simp [eSym]
    | succ k=>
      have ha:a∉l.toFinset:=by simpa using hl.1
      rw [List.map_cons,eSym,List.toFinset_cons,Finset.powersetCard_succ_insert ha]
      have hdis:Disjoint (l.toFinset.powersetCard (k+1)) ((l.toFinset.powersetCard k).image (insert a)):=by
        apply Finset.disjoint_left.mpr
        intro T hT hI
        obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hI
        exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self _ _))
      have hinj:Set.InjOn (insert a) (↑(l.toFinset.powersetCard k):Set (Finset A)):=by
        intro U hU V hV he
        have hUa:a∉U:=fun h=>ha ((Finset.mem_powersetCard.mp hU).1 h)
        have hVa:a∉V:=fun h=>ha ((Finset.mem_powersetCard.mp hV).1 h)
        have H:=congrArg (fun T:Finset A=>T.erase a) he
        simpa [Finset.erase_insert,hUa,hVa] using H
      rw [Finset.sum_union hdis,Finset.sum_image hinj,ih hl.2,ih hl.2,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.prod_insert]
      exact fun h=>ha ((Finset.mem_powersetCard.mp hT).1 h)
variable {n:ℕ}
def fixedList (xs:List (Fin n)):List (Fin n):=(List.finRange n).filter (fun i=>readAt xs i=i)
lemma fixedList_nodup (xs:List (Fin n)):(fixedList xs).Nodup:=by
  unfold fixedList
  exact (List.nodup_finRange n).filter _
lemma fixedList_seq (σ:Perm (Fin n)):(fixedList (seq σ)).toFinset=σ.supportᶜ:=by
  ext i
  simp [fixedList,readAt_seq,Perm.notMem_support]
def listFixedCoeff (d:Fin n→ℕ) (xs:List (Fin n)) (m k:ℕ):ℕ:=
  if m≤ k then eSym ((fixedList xs).map d) (k-m) else 0
lemma listFixedCoeff_eq (d:Fin n→ℕ) (σ:Perm (Fin n)) (k:ℕ):
    (listFixedCoeff d (seq σ) σ.support.card k:ℝ)=fixedCoeff (fun i=>(d i:ℝ)) σ k:=by
  classical
  unfold listFixedCoeff fixedCoeff
  by_cases h:σ.support.card≤ k
  · rw [if_pos h,eSym_list d (fixedList (seq σ)) (fixedList_nodup _) _,fixedList_seq]
    push_cast
    congr 1
    ext T
    simp only [Finset.mem_powersetCard,Finset.mem_filter,Finset.mem_powerset]
    constructor <;> rintro ⟨hs,he⟩ <;> exact ⟨hs,by omega⟩
  · rw [if_neg h]
    push_cast
    symm
    apply Finset.sum_eq_zero
    intro T hT
    exact False.elim (h (by have:σ.support.card+T.card=k:=(Finset.mem_filter.mp hT).2;omega))
end HuckelGramFixed73
end

section
open HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68
namespace HuckelFastEnum69
variable {A:Type*} [DecidableEq A]
def covers (rs:List (Row A)) (req:List A):Bool:=
  req.all (fun x=>decide (x∈rs.flatMap Prod.snd))
def fastEnum : List (Row A)→List A→List A→ℕ→List (List A)
  | [],_,req,k=>if k=0∧req=[] then [[]] else []
  | (i,opts)::rs,used,req,k=>
    if k>rs.length+1 ∨ covers ((i,opts)::rs) req=false then []
    else (opts.filter (fun x=>decide (x∉used))).flatMap (fun x=>
      (fastEnum rs (x::used) (req.filter (·≠x)) (k-changeCost i x)).map (List.cons x))
lemma valid_flat (rs:List (Row A)) (used:Finset A) (xs:List A)
    (hv:valid rs used xs):∀ x∈xs,x∈rs.flatMap Prod.snd:=by
  induction rs generalizing used xs with
  | nil=>simp [valid] at hv;subst xs;simp
  | cons p rs ih=>
    rcases p with ⟨i,o⟩
    cases xs with
    | nil=>simp
    | cons x xs=>
      simp only [valid] at hv
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp [hv.1]
      · simp [ih _ _ hv.2.2 _ hy]
lemma covers_of_valid (rs:List (Row A)) (used:Finset A) (xs req:List A)
    (h:valid rs used xs) (hr:∀ x∈req,x∈xs):covers rs req=true:=by
  unfold covers
  apply List.all_eq_true.mpr
  intro x hx
  exact decide_eq_true (valid_flat rs used xs h x (hr x hx))
lemma covered_cons (x:A) (xs req:List A):
    (∀ y∈req,y∈x::xs)↔∀ y∈req.filter (·≠x),y∈xs:=by
  constructor
  · intro h y hy
    obtain ⟨hy,hne⟩:=List.mem_filter.mp hy
    exact (List.mem_cons.mp (h y hy)).resolve_left (of_decide_eq_true hne)
  · intro h y hy
    by_cases he:y=x
    · simp [he]
    · exact List.mem_cons_of_mem _ (h y (List.mem_filter.mpr ⟨hy,decide_eq_true he⟩))
theorem mem_fast (rs:List (Row A)) (used req:List A) (k:ℕ) (xs:List A):
    xs∈fastEnum rs used req k↔valid rs used.toFinset xs∧k≤ moved rs xs∧(∀ x∈req,x∈xs):=by
  induction rs generalizing used req k xs with
  | nil=>
    cases xs with
    | nil=>simp [fastEnum,valid,moved,List.eq_nil_iff_forall_not_mem]
    | cons x xs=>by_cases h:k=0∧req=[] <;> simp [fastEnum,valid,h]
  | cons p rs ih=>
    rcases p with ⟨i,o⟩
    by_cases hp:k>rs.length+1 ∨ covers ((i,o)::rs) req=false
    · rw [fastEnum,if_pos hp]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hv,hk,hr⟩
      rcases hp with he|he
      · have :=moved_le_length ((i,o)::rs) xs
        simp only [List.length_cons] at this
        omega
      · have :=covers_of_valid _ _ _ _ hv hr
        simp_all
    · rw [fastEnum,if_neg hp]
      cases xs with
      | nil=>simp [valid]
      | cons x xs=>
        simp only [List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map,valid,moved,List.mem_toFinset]
        constructor
        · rintro ⟨y,⟨hy,hused⟩,ys,hys,he⟩
          obtain ⟨rfl,rfl⟩:=List.cons.inj he
          obtain ⟨hv,hk,hr⟩:=(ih _ _ _ _).mp hys
          rw [List.toFinset_cons] at hv
          exact ⟨⟨hy,hused,hv⟩,by omega,(covered_cons _ _ _).mpr hr⟩
        · rintro ⟨⟨hx,hused,hv⟩,hk,hr⟩
          exact ⟨x,⟨hx,hused⟩,xs,(ih _ _ _ _).mpr ⟨by simpa only [List.toFinset_cons] using hv,by omega,(covered_cons _ _ _).mp hr⟩,rfl⟩
theorem fast_nodup (rs:List (Row A)) (used req:List A) (k:ℕ)
    (hn:∀ p∈rs,p.2.Nodup):(fastEnum rs used req k).Nodup:=by
  induction rs generalizing used req k with
  | nil=>by_cases h:k=0∧req=[] <;> simp [fastEnum,h]
  | cons p rs ih=>
    rcases p with ⟨i,o⟩
    by_cases h:k>rs.length+1 ∨ covers ((i,o)::rs) req=false
    · simp [fastEnum,h]
    · rw [fastEnum,if_neg h]
      apply List.nodup_flatMap.mpr
      refine ⟨?_,?_⟩
      · intro x hx
        exact (ih _ _ _ (fun q hq=>hn _ (by simp [hq]))).map (fun a b h=>(List.cons.inj h).2)
      · have hnod:(o.filter (fun x=>decide (x∉used))).Nodup:=(hn (i,o) (by simp)).filter _
        exact hnod.imp (fun {x y} hne l hlx hly=>by
          obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hlx
          obtain ⟨b,hb,he⟩:=List.mem_map.mp hly
          exact hne (List.cons.inj he).1.symm)
def fastAssignments {n:ℕ} (opts:Fin n→List (Fin n)) (k:ℕ):List (List (Fin n)):=
  (fastEnum (rows n opts) [] (List.finRange n) k).filter (fun xs=>moved (rows n opts) xs=k)
lemma valid_all {n:ℕ} (opts:Fin n→List (Fin n)) (xs:List (Fin n))
    (hv:valid (rows n opts) ∅ xs):∀ x:Fin n,x∈xs:=by
  have hlen:=valid_length _ _ _ hv
  have hnd:=valid_nodup _ _ _ hv
  have hcard:xs.toFinset.card=n:=by rw [List.toFinset_card_of_nodup hnd,hlen];simp [rows]
  have he:xs.toFinset=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcard.ge)
  intro x
  exact List.mem_toFinset.mp (he.symm ▸ Finset.mem_univ x)
theorem assignments_perm {n:ℕ} (opts:Fin n→List (Fin n)) (k:ℕ) (hn:∀ i,(opts i).Nodup):
    List.Perm (fastAssignments opts k) (assignments opts k):=by
  have hr:∀ p∈rows n opts,p.2.Nodup:=by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hn i
  unfold fastAssignments assignments
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (fast_nodup _ _ _ _ hr).filter _
  · exact (enum_nodup _ _ _ hr).filter _
  ext xs
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_fast,mem_enum,List.toFinset_nil]
  constructor
  · rintro ⟨⟨h,hk,_⟩,he⟩;exact ⟨⟨h,hk⟩,he⟩
  · rintro ⟨⟨h,hk⟩,he⟩;exact ⟨⟨h,hk,fun x hx=>valid_all opts xs h x⟩,he⟩
end HuckelFastEnum69
end

section
open scoped BigOperators
open HuckelAssignmentTable68 HuckelAssignmentPerm68 HuckelAssignmentEnum68
namespace HuckelFastSign69
variable {A:Type*} [LT A] [DecidableLT A]
def listSign : List A→ℤ
  | []=>1
  | x::xs=>(xs.map (fun y=>if x<y then 1 else -1)).prod*listSign xs
variable {B:Type*} [LinearOrder B]
lemma sign_ordered (l:List B) (h:l.Pairwise (·<·)) (f:B→A):
    listSign (l.map f)=∏ j∈l.toFinset,∏ i∈l.toFinset.filter (·<j),if f i<f j then 1 else -1:=by
  induction l with
  | nil=>simp [listSign]
  | cons x xs ih=>
    rw [List.pairwise_cons] at h
    have hn:x∉xs:=fun hx=>lt_irrefl _ (h.1 _ hx)
    have hnd:xs.Nodup:=h.2.imp (fun h=>ne_of_lt h)
    rw [List.map_cons,listSign,ih h.2,List.toFinset_cons,Finset.prod_insert (by simpa)]
    have h0:(insert x xs.toFinset).filter (·<x)=∅:=by
      ext y
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.notMem_empty,iff_false,not_and]
      rintro (rfl|hy)
      · exact lt_irrefl _
      · exact not_lt_of_ge (le_of_lt (h.1 y (List.mem_toFinset.mp hy)))
    rw [h0,Finset.prod_empty,one_mul]
    have he (j:B) (hj:j∈xs.toFinset):
        (insert x xs.toFinset).filter (·<j)=insert x (xs.toFinset.filter (·<j)):=by
      rw [Finset.filter_insert,if_pos (h.1 j (List.mem_toFinset.mp hj))]
    have hp (j:B) (hj:j∈xs.toFinset):
        (∏ i∈(insert x xs.toFinset).filter (·<j),if f i<f j then 1 else -1)=
        (if f x<f j then (1:ℤ) else -1)*(∏ i∈xs.toFinset.filter (·<j),if f i<f j then 1 else -1):=by
      rw [he j hj,Finset.prod_insert]
      exact fun hx=>hn (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    rw [List.map_map,←List.prod_toFinset _ hnd,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    exact (hp j hj).symm
lemma listSign_eq_intsign {n:ℕ} (xs:List (Fin n)) (hl:xs.length=n):
    listSign xs=intsign xs:=by
  have hmap:(List.finRange n).map (readAt xs)=xs:=by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp [readAt,List.getElem?_eq_getElem h2]
  have hp:(List.finRange n).Pairwise (·<·):=by
    exact List.pairwise_lt_finRange n
  calc
    listSign xs=listSign ((List.finRange n).map (readAt xs)):=congrArg listSign hmap.symm
    _ = _:=by
      rw [sign_ordered _ hp]
      have he (j:Fin n):(Finset.univ:Finset (Fin n)).filter (·<j)=Finset.Iio j:=by ext i;simp
      simp only [List.toFinset_finRange,he,intsign]
end HuckelFastSign69
end

noncomputable section
open HuckelCoefficientTable68 HuckelAssignmentTable68 HuckelVectorCertificate68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelAssignmentCert68
variable {n:ℕ}
def canonicalRows (l:Table (List ℤ)):Table (List ℤ):=
  l.map (fun p=>(canon p.1,p.2))
def negateRows (l:Table (List ℤ)):Table (List ℤ):=
  l.map (fun p=>(p.1,-p.2))
lemma eval_canonical (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (l:Table (List ℤ)):
    eval (fun w=>loss (vecPhase θ es w)) (canonicalRows l)=eval (fun w=>loss (vecPhase θ es w)) l:=by
  simp [canonicalRows,eval,List.map_map,Function.comp_def,canon_loss]
lemma eval_negate (f:List ℤ→ℝ) (l:Table (List ℤ)):
    eval f (negateRows l)= -eval f l:=by
  induction l with
  | nil=>simp [eval,negateRows]
  | cons p l ih=>
    change ((-p.2:ℤ):ℝ)*f p.1+eval f (negateRows l)= -((p.2:ℝ)*f p.1+eval f l)
    rw [ih];push_cast;ring
def residual (xs:Table (List ℤ)) (as:List (Allocation (List ℤ))):Table (List ℤ):=
  aggregate (xs++negateRows (canonicalRows (certificateRows as [])))
def validAlloc (m:ℕ) (a:Allocation (List ℤ)):Prop:=
  a.2.1.length=m∧a.2.2.1.length=m∧a.1=List.zipWith (·+·) a.2.1 a.2.2.1
instance decValidAlloc (m:ℕ) (a:Allocation (List ℤ)):Decidable (validAlloc m a):=by
  unfold validAlloc
  infer_instance
theorem verified_coeff (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (xs:Table (List ℤ))
    (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual xs as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) xs:=by
  let z:=vecPhase θ es
  have hu:∀ w,‖z w‖=1:=vecPhase_unit θ es
  have h:=certificate_nonneg z hu as [] (by
    intro a ha
    obtain ⟨h1,h2,h3⟩:=hA a ha
    rw [h3]
    exact phase_add θ es a.2.1 a.2.2.1 h1 h2) (by simp)
  have hr:=residual_nonneg z hu (residual xs as) hR
  change 0≤ eval (fun w=>loss (vecPhase θ es w)) (residual xs as) at hr
  rw [residual,eval_aggregate,eval_append,eval_negate,eval_canonical] at hr
  change 0≤ eval (fun w=>loss (vecPhase θ es w)) (certificateRows as []) at h
  linarith
end HuckelAssignmentCert68
end

noncomputable section
open HuckelFastEnum69 HuckelFastSign69 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelFastCert69
variable {n:ℕ}
def fastRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (fastAssignments opts k).map (fun xs=>(canon (exponents es xs),listSign xs*(-1)^(k/2)))
lemma fastRows_perm (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup):List.Perm (fastRows opts es k) (coeffRows opts es k):=by
  unfold fastRows coeffRows
  have he:(fastAssignments opts k).map (fun xs=>(canon (exponents es xs),listSign xs*(-1)^(k/2)))=
      (fastAssignments opts k).map (fun xs=>(canon (exponents es xs),intcoeff opts xs)):=by
    apply List.map_congr_left
    intro xs hx
    unfold fastAssignments at hx
    obtain ⟨hx,hm⟩:=List.mem_filter.mp hx
    obtain ⟨hv,_,_⟩:=(mem_fast _ _ _ _ _).mp hx
    have hl:xs.length=n:=by simpa [rows] using valid_length _ _ _ hv
    have hk:moved (rows n opts) xs=k:=of_decide_eq_true hm
    rw [listSign_eq_intsign xs hl,intcoeff,hk]
  rw [he]
  exact (assignments_perm opts k hn).map _
theorem eval_fast (f:List ℤ→ℝ) (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup):eval f (fastRows opts es k)=eval f (coeffRows opts es k):=by
  unfold eval
  exact ((fastRows_perm opts es k hn).map _).sum_eq
theorem verified_fast_coeff (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (opts:Fin n→List (Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup) (as:List (Allocation (List ℤ)))
    (hA:∀ a∈as,validAlloc es.length a) (hR:∀ p∈residual (fastRows opts es k) as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  rw [←eval_fast _ _ _ _ hn]
  exact verified_coeff θ es _ as hA hR
end HuckelFastCert69
end

noncomputable section
open HuckelFastEnum69 HuckelFastSign69 HuckelFastCert69 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelBitEnum70
variable {n:ℕ}
def mask : List (Fin n)→ℕ
  | []=>0
  | x::xs=>(2^x.val) ||| mask xs
lemma mask_bit (xs:List (Fin n)) (j:ℕ):
    (mask xs).testBit j=xs.any (fun x=>decide (x.val=j)):=by
  induction xs with
  | nil=>simp [mask]
  | cons x xs ih=>simp [mask,Nat.testBit_two_pow,ih]
lemma mask_mem (xs:List (Fin n)) (x:Fin n):
    (mask xs).testBit x.val=decide (x∈xs):=by
  rw [mask_bit]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,h⟩
    exact (Fin.ext h : y=x) ▸ hy
  · intro hx;exact ⟨x,hx,rfl⟩
lemma mask_zero (xs:List (Fin n)):mask xs=0↔xs=[]:=by
  cases xs with
  | nil=>simp [mask]
  | cons x xs=>
    constructor
    · intro h
      have hb:=congrArg (fun a:ℕ=>a.testBit x.val) h
      rw [mask_mem] at hb
      simp at hb
    · simp
lemma mask_subset (xs ys:List (Fin n)):
    mask xs &&& mask ys=mask xs ↔ ∀ x∈xs,x∈ys:=by
  constructor
  · intro h x hx
    have hb:=congrArg (fun a:ℕ=>a.testBit x.val) h
    simp [Nat.testBit_and,mask_mem,hx] at hb
    exact hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hb:(mask xs).testBit j
    · simp
    · have ha:xs.any (fun x=>decide (x.val=j))=true:=by rwa [←mask_bit]
      obtain ⟨x,hx,hj⟩:=List.any_eq_true.mp ha
      have hby:ys.any (fun x=>decide (x.val=j))=true:=List.any_eq_true.mpr ⟨x,h x hx,hj⟩
      rw [←mask_bit] at hby
      simp [hby]
lemma covers_mask (rs:List (Row (Fin n))) (req:List (Fin n)):
    covers rs req=true ↔ mask req &&& mask (rs.flatMap Prod.snd)=mask req:=by
  simp [covers,List.all_eq_true,mask_subset]
def clear (m:ℕ) (x:Fin n):ℕ:=m ^^^ (m &&& 2^x.val)
lemma mask_clear (xs:List (Fin n)) (x:Fin n):
    clear (mask xs) x=mask (xs.filter (·≠x)):=by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [clear,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow,mask_bit,mask_bit]
  by_cases hx:x.val=j
  · simp only [hx,decide_true,Bool.and_true,Bool.xor_self ]
    symm
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨y,hy,hyj⟩:=List.any_eq_true.mp h
    obtain ⟨_,hne⟩:=List.mem_filter.mp hy
    exact (of_decide_eq_true hne) (Fin.ext ((of_decide_eq_true hyj).trans hx.symm))
  · simp only [hx,decide_false,Bool.and_false,Bool.xor_false]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      obtain ⟨y,hy,hyj⟩:=List.any_eq_true.mp h
      have hne:y≠x:=fun e=>hx ((congrArg Fin.val e).symm.trans (of_decide_eq_true hyj))
      exact List.any_eq_true.mpr ⟨y,List.mem_filter.mpr ⟨hy,decide_eq_true hne⟩,hyj⟩
    · intro h
      obtain ⟨y,hy,hyj⟩:=List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨y,(List.mem_filter.mp hy).1,hyj⟩
def decorate : List (Row (Fin n))→List (Row (Fin n)×ℕ)
  | []=>[]
  | r::rs=>(r,mask ((r::rs).flatMap Prod.snd))::decorate rs
@[simp] lemma decorate_len (rs:List (Row (Fin n))):(decorate rs).length=rs.length:=by
  induction rs <;> simp [decorate, *]
def bitEnum : List (Row (Fin n)×ℕ)→ℕ→ℕ→ℕ→List (List (Fin n))
  | [],_,req,k=>if k=0∧req=0 then [[]] else []
  | ((i,o),suffix)::rs,used,req,k=>
    if k>rs.length+1 ∨ req &&& suffix≠req then []
    else (o.filter (fun x=>!(used.testBit x.val))).flatMap (fun x=>
      (bitEnum rs (2^x.val ||| used) (clear req x) (k-changeCost i x)).map (List.cons x))
theorem bitEnum_eq (rs:List (Row (Fin n))) (used req:List (Fin n)) (k:ℕ):
    bitEnum (decorate rs) (mask used) (mask req) k=fastEnum rs used req k:=by
  induction rs generalizing used req k with
  | nil=>simp [decorate,bitEnum,fastEnum,mask_zero]
  | cons r rs ih=>
    rcases r with ⟨i,o⟩
    have hc:(mask req &&& mask (((i,o)::rs).flatMap Prod.snd)≠mask req) ↔ covers ((i,o)::rs) req=false:=by
      have hh:=covers_mask ((i,o)::rs) req
      cases hb:covers ((i,o)::rs) req <;> simp_all
    simp only [decorate,bitEnum,fastEnum,decorate_len,hc,mask_mem,decide_not]
    congr 1
    congr 1
    funext x
    rw [mask_clear,←mask,ih]
    simp only [decide_not]
def bitAssignments (opts:Fin n→List (Fin n)) (k:ℕ):List (List (Fin n)):=
  (bitEnum (decorate (rows n opts)) 0 (mask (List.finRange n)) k).filter (fun xs=>moved (rows n opts) xs=k)
theorem bitAssignments_eq (opts:Fin n→List (Fin n)) (k:ℕ):bitAssignments opts k=fastAssignments opts k:=by
  unfold bitAssignments fastAssignments
  rw [show (0:ℕ)=mask ([]:List (Fin n)) by rfl,bitEnum_eq]
def bitRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (bitAssignments opts k).map (fun xs=>(canon (exponents es xs),listSign xs*(-1)^(k/2)))
theorem bitRows_eq (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):
    bitRows opts es k=fastRows opts es k:=by unfold bitRows fastRows;rw [bitAssignments_eq]
theorem verified_bit_coeff (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (opts:Fin n→List (Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup) (as:List (Allocation (List ℤ)))
    (hA:∀ a∈as,validAlloc es.length a) (hR:∀ p∈residual (bitRows opts es k) as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  rw [bitRows_eq] at hR
  exact verified_fast_coeff θ es opts k hn as hA hR
end HuckelBitEnum70
end

section
open HuckelFastSign69
namespace HuckelIncrementalSign72
variable {A:Type*} [LT A] [DecidableLT A]
def crossSign (xs ys:List A):ℤ:=(xs.map (fun x=>(ys.map (fun y=>if x<y then (1:ℤ) else -1)).prod)).prod
lemma cross_cons (x:A) (xs ys:List A):
    crossSign (x::xs) ys=(ys.map (fun y=>if x<y then (1:ℤ) else -1)).prod*crossSign xs ys:=by
  rfl
lemma listSign_append (xs ys:List A):listSign (xs++ys)=listSign xs*listSign ys*crossSign xs ys:=by
  induction xs with
  | nil=>simp [listSign,crossSign]
  | cons x xs ih=>
    simp only [List.cons_append,listSign,List.map_append,List.prod_append,ih,cross_cons]
    ring
lemma cross_single (xs:List A) (y:A):
    crossSign xs [y]=(xs.map (fun x=>if x<y then (1:ℤ) else -1)).prod:=by
  unfold crossSign
  congr 1
  apply List.map_congr_left
  intro x hx
  simp
lemma append_single_sign (xs:List A) (y:A):
    listSign (xs++[y])=listSign xs*(xs.map (fun x=>if x<y then (1:ℤ) else -1)).prod:=by
  rw [listSign_append,cross_single]
  simp [listSign]
end HuckelIncrementalSign72
end

section
open HuckelBitEnum70 HuckelFastEnum69 HuckelAssignmentEnum68 HuckelFastSign69 HuckelIncrementalSign72
namespace HuckelWeightedEnum72
variable {n:ℕ}
def rowWeight (w:Fin n→Fin n→ℤ) : List (Row (Fin n))→List (Fin n)→ℤ
  | (i,_)::rs,x::xs=>w i x+rowWeight w rs xs
  | _,_=>0
def weightedEnum (w:Fin n→Fin n→ℤ) : List (Row (Fin n)×ℕ)→ℕ→ℕ→ℕ→List (Fin n)→ℕ→ℤ→ℤ→List (ℕ×ℤ×ℤ)
  | [],_,req,k,_,m,v,s=>if k=0∧req=0 then [(m,v,s)] else []
  | ((i,o),suffix)::rs,used,req,k,pre,m,v,s=>
    if k>rs.length+1∨req &&& suffix≠req then []
    else (o.filter (fun x=>!(used.testBit x.val))).flatMap (fun x=>
      weightedEnum w rs (2^x.val ||| used) (clear req x) (k-changeCost i x) (pre++[x])
        (m+changeCost i x) (v+w i x) (s*(pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod))
lemma weightedEnum_eq (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (used req k:ℕ) (pre:List (Fin n)) (m:ℕ) (v:ℤ):
    weightedEnum w rs used req k pre m v (listSign pre)=
      (bitEnum rs used req k).map (fun xs=>(m+moved (rs.map Prod.fst) xs,v+rowWeight w (rs.map Prod.fst) xs,listSign (pre++xs))):=by
  induction rs generalizing used req k pre m v with
  | nil=>by_cases h:k=0∧req=0 <;> simp [weightedEnum,bitEnum,h,moved,rowWeight]
  | cons r rs ih=>
    rcases r with ⟨⟨i,o⟩,suffix⟩
    by_cases h:k>rs.length+1∨req &&& suffix≠req
    · simp [weightedEnum,bitEnum,h]
    · simp only [weightedEnum,bitEnum,h,if_false,List.map_flatMap]
      congr 1
      funext x
      rw [←append_single_sign,ih,List.map_map]
      apply List.map_congr_left
      intro xs hx
      simp [moved,rowWeight,List.append_assoc,add_assoc,Function.comp_def]
end HuckelWeightedEnum72
end

section
open HuckelGramFixed73 HuckelWeightedEnum72 HuckelIncrementalSign72 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelFastSign69
namespace HuckelGramEnum74
variable {n:ℕ}
def diagWeights (d:Fin n→ℕ) (rs:List (Row (Fin n))) (xs:List (Fin n)):List ℕ:=
  (rs.zip xs).filterMap (fun p=>if p.1.1=p.2 then some (d p.1.1) else none)
def gramEnum (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ):List (Row (Fin n)×ℕ)→ℕ→ℕ→
    List (Fin n)→ℕ→ℤ→ℤ→List ℕ→List (ℕ×ℤ×ℤ×List ℕ)
  | [],_,req,_,m,v,s,ds=>if req=0 then [(m,v,s,ds)] else []
  | ((i,o),suffix)::rs,used,req,pre,m,v,s,ds=>
    if req &&& suffix≠req then []
    else (o.filter (fun x=>!(used.testBit x.val))).flatMap (fun x=>
      gramEnum d w rs (2^x.val ||| used) (clear req x) (pre++[x])
        (m+changeCost i x) (v+w i x) (s*(pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod)
        (ds++if i=x then [d i] else []))
theorem gramEnum_eq (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (used req:ℕ) (pre:List (Fin n)) (m:ℕ) (v:ℤ) (ds:List ℕ):
    gramEnum d w rs used req pre m v (listSign pre) ds=
      (bitEnum rs used req 0).map (fun xs=>(m+moved (rs.map Prod.fst) xs,v+rowWeight w (rs.map Prod.fst) xs,listSign (pre++xs),ds++diagWeights d (rs.map Prod.fst) xs)):=by
  induction rs generalizing used req pre m v ds with
  | nil=>by_cases h:req=0 <;> simp [gramEnum,bitEnum,h,moved,rowWeight,diagWeights]
  | cons q rs ih=>
    rcases q with ⟨⟨i,o⟩,suffix⟩
    by_cases h:req &&& suffix≠req
    · simp [gramEnum,bitEnum,h]
    · simp only [gramEnum,bitEnum,h,if_false,List.map_flatMap,zero_tsub,Nat.not_lt_zero,false_or]
      congr 1
      funext x
      rw [←append_single_sign,ih,List.map_map]
      apply List.map_congr_left
      intro xs hx
      by_cases he:i=x <;> simp [moved,rowWeight,diagWeights,he,List.append_assoc,add_assoc,Function.comp_def]
end HuckelGramEnum74
end

noncomputable section
open scoped BigOperators
open Equiv HuckelGramLoss73 HuckelGramFixed73 HuckelFastSign69 HuckelAssignmentTable68 HuckelAssignmentPerm68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelVectorCertificate68 HuckelThreeHex60 HuckelFourier61 HuckelCycleDet59
namespace HuckelGramVector73
variable {n r:ℕ}
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def sumVec (m:ℕ):List (List ℤ)→List ℤ
  | []=>List.replicate m 0
  | x::xs=>List.zipWith (·+·) x (sumVec m xs)
lemma sumVec_length (m:ℕ) (xs:List (List ℤ)) (h:∀ x∈xs,x.length=m):(sumVec m xs).length=m:=by
  induction xs with
  | nil=>simp [sumVec]
  | cons x xs ih=>simp [sumVec,h x (by simp),ih (fun z hz=>h z (by simp [hz]))]
lemma zeroAngle (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)):
    vecAngle θ es (List.replicate es.length 0)=0:=by
  induction es with
  | nil=>simp [vecAngle]
  | cons e es ih=>
    simp only [List.length_cons,List.replicate_succ,vecAngle,List.zip_cons_cons,List.map_cons,List.sum_cons,Int.cast_zero,zero_mul,zero_add]
    exact ih
lemma phase_sumVec (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (xs:List (List ℤ))
    (h:∀ x∈xs,x.length=es.length):vecPhase θ es (sumVec es.length xs)=(xs.map (vecPhase θ es)).prod:=by
  induction xs with
  | nil=>change Complex.exp (Complex.I*vecAngle θ es (List.replicate es.length 0))=1;simp [zeroAngle]
  | cons x xs ih=>
    rw [sumVec,phase_add θ es _ _ (h x (by simp)) (sumVec_length _ _ (fun a ha=>h a (by simp [ha]))),ih (fun a ha=>h a (by simp [ha]))]
    rfl
def rowVector (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (xs:List (Fin r)):List ℤ:=
  sumVec es.length ((List.finRange r).map (fun i=>w i (readAt xs i)))
lemma rowVector_phase (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (σ:Perm (Fin r)):
    vecPhase θ es (rowVector es w (seq σ))=monomial z σ:=by
  unfold rowVector monomial
  rw [phase_sumVec θ es _ (by intro v hv;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hv;exact hw _ _)]
  simp only [List.map_map,Function.comp_def,readAt_seq,←hz]
  rw [←List.prod_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]
  symm
  apply Finset.prod_subset (Finset.subset_univ σ.support)
  intro i _ hi
  rw [Perm.notMem_support.mp hi,hdiag]
def rowsFor (opts:Fin r→List (Fin r)) (d:Fin r→ℕ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k m:ℕ):Table (List ℤ):=
  (assignments opts m).map (fun xs=>(canon (rowVector es w xs),intsign xs*(listFixedCoeff d xs m k:ℤ)))
def gramRows (opts:Fin r→List (Fin r)) (d:Fin r→ℕ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):Table (List ℤ):=
  (List.range (r+1)).flatMap (rowsFor opts d es w k)
lemma eval_rowsFor (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k m:ℕ):
    eval (fun v=>loss (vecPhase θ es v)) (rowsFor opts d es w k m)=
    ∑ σ∈Finset.univ.filter (fun σ:Perm (Fin r)=>good A σ∧σ.support.card=m),
      pSign σ*fixedCoeff (fun i=>(d i:ℝ)) σ k*loss (monomial z σ):=by
  classical
  have hperm (σ:Perm (Fin r)):good A σ↔permitted opts σ:=by
    unfold good permitted
    simp only [hopts]
    exact ⟨fun h i=>(eq_or_ne (σ i) i).elim Or.inl (fun hne=>Or.inr (h i hne)),fun h i hne=>(h i).resolve_left hne⟩
  unfold rowsFor eval
  rw [List.map_map,←sum_assignments opts hn m]
  apply Finset.sum_congr
  · ext σ;simp [hperm]
  · intro σ hσ
    have hm:σ.support.card=m:=(Finset.mem_filter.mp hσ).2.2
    simp only [Function.comp_def]
    rw [←hm,intsign_seq]
    push_cast
    rw [listFixedCoeff_eq,canon_loss,rowVector_phase θ es w hw z hz hdiag σ]
    unfold pSign
    push_cast
    ring
lemma eval_flatRange (f:List ℤ→ℝ) (g:ℕ→Table (List ℤ)) (m:ℕ):
    eval f ((List.range m).flatMap g)=∑ k∈Finset.range m,eval f (g k):=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [List.range_succ,List.flatMap_append,eval_append,ih,Finset.sum_range_succ];simp [eval]
theorem eval_gramRows (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ):
    eval (fun v=>loss (vecPhase θ es v)) (gramRows opts d es w k)=lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  classical
  rw [gramRows,eval_flatRange]
  simp_rw [eval_rowsFor A opts hopts hn d θ es w hw z hz hdiag]
  unfold lossCoeff
  let S:=Finset.univ.filter (good A)
  have hm:∀ σ∈S,σ.support.card∈Finset.range (r+1):=by
    intro σ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ σ.support))
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ext σ
  simp [S,and_assoc]
end HuckelGramVector73
end

noncomputable section
open scoped BigOperators
open Equiv HuckelGramLoss73 HuckelGramFixed73 HuckelGramVector73 HuckelFastSign69 HuckelFastEnum69 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60 HuckelFourier61 HuckelCycleDet59
namespace HuckelGramAllRows73
variable {n r:ℕ}
def allAssignments (opts:Fin r→List (Fin r)):List (List (Fin r)):=fastEnum (rows r opts) [] (List.finRange r) 0
lemma allAssignments_perm (opts:Fin r→List (Fin r)) (hn:∀ i,(opts i).Nodup):
    List.Perm (allAssignments opts) (enumeration (rows r opts) ∅ 0):=by
  have hr:∀ p∈rows r opts,p.2.Nodup:=by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hn i
  unfold allAssignments
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact fast_nodup _ _ _ _ hr
  · exact enum_nodup _ _ _ hr
  ext xs
  simp only [List.mem_toFinset,mem_fast,mem_enum,List.toFinset_nil]
  constructor
  · rintro ⟨h,hk,_⟩;exact ⟨h,hk⟩
  · rintro ⟨h,hk⟩;exact ⟨h,hk,fun x hx=>valid_all opts xs h x⟩
def allRows (opts:Fin r→List (Fin r)) (d:Fin r→ℕ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):Table (List ℤ):=
  (allAssignments opts).map (fun xs=>(canon (rowVector es w xs),listSign xs*(listFixedCoeff d xs (moved (rows r opts) xs) k:ℤ)))
lemma allRows_intsign (opts:Fin r→List (Fin r)) (d:Fin r→ℕ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):
    allRows opts d es w k=(allAssignments opts).map (fun xs=>(canon (rowVector es w xs),intsign xs*(listFixedCoeff d xs (moved (rows r opts) xs) k:ℤ))):=by
  unfold allRows
  apply List.map_congr_left
  intro xs hx
  obtain ⟨hv,_,_⟩:=(mem_fast _ _ _ _ _).mp hx
  have hl:xs.length=r:=by simpa [rows] using valid_length _ _ _ hv
  rw [listSign_eq_intsign _ hl]
theorem eval_allRows (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ):
    eval (fun v=>loss (vecPhase θ es v)) (allRows opts d es w k)=lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  classical
  have hperm (σ:Perm (Fin r)):good A σ↔permitted opts σ:=by
    unfold good permitted
    simp only [hopts]
    exact ⟨fun h i=>(eq_or_ne (σ i) i).elim Or.inl (fun hne=>Or.inr (h i hne)),fun h i hne=>(h i).resolve_left hne⟩
  rw [allRows_intsign]
  unfold eval
  have hP:=((allAssignments_perm opts hn).map fun xs=>(canon (rowVector es w xs),intsign xs*(listFixedCoeff d xs (moved (rows r opts) xs) k:ℤ))).map
    (fun p:List ℤ×ℤ=>(p.2:ℝ)*loss (vecPhase θ es p.1))
  rw [hP.sum_eq,List.map_map,←enum_sum opts 0 hn]
  unfold lossCoeff
  apply Finset.sum_congr
  · ext σ;simp [hperm]
  · intro σ hσ
    simp only [Function.comp_def]
    rw [intsign_seq,moved_seq]
    push_cast
    rw [listFixedCoeff_eq,canon_loss,rowVector_phase θ es w hw z hz hdiag σ]
    unfold pSign
    push_cast
    ring
theorem verified_gramRows (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ)
    (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual (aggregate (allRows opts d es w k)) as,0≤ p.2):
    0≤ lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  rw [←eval_allRows A opts hopts hn d θ es w hw z hz hdiag k,←eval_aggregate]
  exact verified_coeff θ es _ as hA hR
end HuckelGramAllRows73
end

noncomputable section
open HuckelBitEnum70 HuckelFastEnum69 HuckelFastSign69 HuckelFastCert69 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelPackedRows70
def pack : List ℤ→ℕ
  | []=>0
  | x::xs=>(x+1).toNat+3*pack xs
def unpack : ℕ→ℕ→List ℤ
  | 0,_=>[]
  | m+1,b=>(Int.ofNat (b%3)-1)::unpack m (b/3)
lemma unpack_pack (xs:List ℤ) (h:∀ x∈xs,-1≤ x∧x≤1):unpack xs.length (pack xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:((x+1).toNat:ℤ)=x+1:=Int.toNat_of_nonneg (by omega)
    have hlt:(x+1).toNat<3:=by omega
    have hmod:((x+1).toNat+3*pack xs)%3=(x+1).toNat:=by omega
    have hdiv:((x+1).toNat+3*pack xs)/3=pack xs:=by omega
    simp only [List.length_cons,pack,unpack,hmod,hdiv]
    rw [ih (fun z hz=>h z (by simp [hz]))]
    congr 1
    change ((x+1).toNat:ℤ)-1=x
    rw [ht]
    ring
variable {n:ℕ}
lemma exponent_bound (es:List (Fin n×Fin n)) (xs:List (Fin n)) :
    ∀ x∈exponents es xs,-1≤ x∧x≤1:=by
  intro x hx
  unfold exponents at hx
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
  split_ifs <;> omega
lemma canon_bound (xs:List ℤ) (h:∀ x∈xs,-1≤ x∧x≤1):
    ∀ x∈canon xs,-1≤ x∧x≤1:=by
  unfold canon
  split_ifs
  · exact h
  · intro x hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    have :=h y hy
    omega
lemma canon_len (xs:List ℤ):(canon xs).length=xs.length:=by
  unfold canon
  split_ifs <;> simp
lemma bitRows_valid (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ)
    (p:List ℤ×ℤ) (hp:p∈bitRows opts es k):p.1.length=es.length∧∀ x∈p.1,-1≤ x∧x≤1:=by
  unfold bitRows at hp
  obtain ⟨xs,hxs,rfl⟩:=List.mem_map.mp hp
  exact ⟨by simp [canon_len,exponents],canon_bound _ (exponent_bound es xs)⟩
def packedRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table ℕ:=
  (bitRows opts es k).map (fun p=>(pack p.1,p.2))
def decodedRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (aggregate (packedRows opts es k)).map (fun p=>(unpack es.length p.1,p.2))
theorem eval_decoded (f:List ℤ→ℝ) (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):
    eval f (decodedRows opts es k)=eval f (bitRows opts es k):=by
  have h1:eval f (decodedRows opts es k)=eval (fun b=>f (unpack es.length b)) (aggregate (packedRows opts es k)):=by
    simp [decodedRows,eval,List.map_map,Function.comp_def]
  rw [h1,eval_aggregate]
  unfold packedRows eval
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hv:=bitRows_valid opts es k p hp
  have hu:unpack es.length (pack p.1)=p.1:=by rw [←hv.1,unpack_pack _ hv.2]
  simp [Function.comp_def,hu]
theorem verified_packed (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (opts:Fin n→List (Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup) (as:List (Allocation (List ℤ)))
    (hA:∀ a∈as,validAlloc es.length a) (hR:∀ p∈residual (decodedRows opts es k) as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  rw [←eval_fast _ _ _ _ hn,←bitRows_eq,←eval_decoded]
  exact verified_coeff θ es _ as hA hR
end HuckelPackedRows70
end

section
open scoped BigOperators
open HuckelWeightedEnum72 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelPackedRows70
namespace HuckelEdgeWeight72
variable {n:ℕ}
def signedPack : List ℤ→ℤ
  | []=>0
  | x::xs=>x+3*signedPack xs
def edgeWeight : List (Fin n×Fin n)→Fin n→Fin n→ℤ
  | [],_,_=>0
  | (u,v)::es,i,j=>(if i=v∧j=u then 1 else 0)-(if i=u∧j=v then 1 else 0)+3*edgeWeight es i j
lemma rowWeight_sum (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n))) (xs:List (Fin n)) (hl:xs.length=rs.length):
    rowWeight w rs xs=∑ i:Fin rs.length,w rs[i.val].1 (xs[i.val]'(hl.symm ▸ i.isLt)):=by
  induction rs generalizing xs with
  | nil=>simp [rowWeight]
  | cons row rs ih=>
    rcases row with ⟨a,opts⟩
    cases xs with
    | nil=>simp at hl
    | cons x xs=>
      have hlen:xs.length=rs.length:=by simpa using hl
      rw [rowWeight,ih xs hlen]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
lemma rowWeight_fin (w:Fin n→Fin n→ℤ) (opts:Fin n→List (Fin n)) (xs:List (Fin n)) (hl:xs.length=n):
    rowWeight w (rows n opts) xs=∑ i:Fin n,w i (readAt xs i):=by
  have hlen:xs.length=(rows n opts).length:=by simp [rows,hl]
  rw [rowWeight_sum _ _ _ hlen]
  have hh:(rows n opts).length=n:=by simp [rows]
  apply Fintype.sum_equiv (finCongr hh)
  intro i
  have hi:i.val<xs.length:=hlen.symm ▸ i.isLt
  simp [rows,finCongr,readAt]
  change w (Fin.cast hh i) xs[i.val] = w (Fin.cast hh i) (xs[i.val]?.getD (Fin.cast hh i))
  simp [List.getElem?_eq_getElem hi]
lemma signedPack_exponents (es:List (Fin n×Fin n)) (xs:List (Fin n)):
    signedPack (exponents es xs)=∑ i:Fin n,edgeWeight es i (readAt xs i):=by
  induction es with
  | nil=>simp [exponents,signedPack,edgeWeight]
  | cons e es ih=>
    rcases e with ⟨u,v⟩
    change (if readAt xs v=u then 1 else 0)-(if readAt xs u=v then 1 else 0)+3*signedPack (exponents es xs)=_
    rw [ih]
    simp only [edgeWeight,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [ite_and]
    simp
lemma weight_exponents (es:List (Fin n×Fin n)) (opts:Fin n→List (Fin n)) (xs:List (Fin n)) (hl:xs.length=n):
    rowWeight (edgeWeight es) (rows n opts) xs=signedPack (exponents es xs):=by
  rw [rowWeight_fin _ _ _ hl, signedPack_exponents]
def offset : ℕ→ℕ
  | 0=>0
  | m+1=>1+3*offset m
lemma signed_offset_pack (xs:List ℤ) (h:∀ x∈xs,-1≤ x∧x≤1):
    (pack xs:ℤ)=signedPack xs+(offset xs.length:ℤ):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:((x+1).toNat:ℤ)=x+1:=Int.toNat_of_nonneg (by omega)
    simp only [pack,signedPack,List.length_cons,offset,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    push_cast
    rw [ht,ih (fun z hz=>h z (by simp [hz]))]
    ring
lemma signedPack_neg (xs:List ℤ):signedPack (xs.map Neg.neg)= -signedPack xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,signedPack,ih];ring
lemma unpack_signed (xs:List ℤ) (h:∀ x∈xs,-1≤ x∧x≤1):
    unpack xs.length (offset xs.length+(signedPack xs).natAbs)=
      (if 0 ≤ signedPack xs then xs else xs.map Neg.neg):=by
  by_cases he:0 ≤ signedPack xs
  · rw [if_pos he]
    have hh:=signed_offset_pack xs h
    have hc:((signedPack xs).natAbs:ℤ)=signedPack xs:=Int.natAbs_of_nonneg he
    have hp:offset xs.length+(signedPack xs).natAbs=pack xs:=by omega
    rw [hp]
    exact unpack_pack xs h
  · rw [if_neg he]
    have hn:∀ x∈xs.map Neg.neg,-1≤ x∧x≤1:=by
      intro x hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      have :=h a ha
      omega
    have hh:=signed_offset_pack (xs.map Neg.neg) hn
    rw [signedPack_neg,List.length_map] at hh
    have hc:((signedPack xs).natAbs:ℤ)= -signedPack xs:=Int.ofNat_natAbs_of_nonpos (by omega)
    have hp:offset xs.length+(signedPack xs).natAbs=pack (xs.map Neg.neg):=by omega
    rw [hp]
    simpa using unpack_pack (xs.map Neg.neg) hn
end HuckelEdgeWeight72
end

noncomputable section
open HuckelEdgeWeight72 HuckelWeightedEnum72 HuckelIncrementalSign72 HuckelBitEnum70 HuckelPackedRows70 HuckelFastEnum69 HuckelFastSign69 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60 HuckelFastCert69
namespace HuckelDirectRows72
variable {n:ℕ}
def directRows (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table ℕ:=
  aggregate (((weightedEnum (edgeWeight es) (decorate (rows n opts)) 0 (mask (List.finRange n)) k [] 0 0 1).filter (fun p=>p.1=k)).map
    (fun p=>(p.2.1.natAbs,p.2.2*(-1)^(k/2))))
def directDecoded (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):Table (List ℤ):=
  (directRows opts es k).map (fun p=>(canon (unpack es.length (offset es.length+p.1)),p.2))
lemma decorate_rows (rs:List (Row (Fin n))):(decorate rs).map Prod.fst=rs:=by
  induction rs <;> simp [decorate, *]
lemma full_length (opts:Fin n→List (Fin n)) (k:ℕ) (xs:List (Fin n))
    (hx:xs∈bitAssignments opts k):xs.length=n:=by
  rw [bitAssignments_eq,fastAssignments] at hx
  have h:valid (rows n opts) ∅ xs:=((mem_fast _ _ _ _ _).mp (List.mem_filter.mp hx).1).1
  simpa [rows] using valid_length _ _ _ h
lemma directRows_eq (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):
    directRows opts es k=aggregate ((bitAssignments opts k).map (fun xs=>((signedPack (exponents es xs)).natAbs,listSign xs*(-1)^(k/2)))):=by
  unfold directRows
  rw [show (1:ℤ)=listSign ([]:List (Fin n)) by rfl,weightedEnum_eq,decorate_rows]
  simp only [zero_add,List.nil_append,List.filter_map,List.map_map]
  congr 1
  change ((bitAssignments opts k).map (fun xs=>((rowWeight (edgeWeight es) (rows n opts) xs).natAbs,listSign xs*(-1)^(k/2))))=_
  apply List.map_congr_left
  intro xs hx
  rw [weight_exponents _ _ _ (full_length _ _ _ hx)]
  rfl
lemma eval_direct (θ:Fin n→Fin n→ℝ) (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ):
    eval (fun w=>loss (vecPhase θ es w)) (directDecoded opts es k)=eval (fun w=>loss (vecPhase θ es w)) (bitRows opts es k):=by
  have h:eval (fun w=>loss (vecPhase θ es w)) (directDecoded opts es k)=
    eval (fun p=>loss (vecPhase θ es (unpack es.length (offset es.length+p)))) (directRows opts es k):=by
    simp [directDecoded,eval,List.map_map,Function.comp_def,canon_loss]
  rw [h,directRows_eq,eval_aggregate]
  unfold bitRows eval
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro xs hx
  simp only [Function.comp_apply]
  have hv:∀ x∈exponents es xs,-1≤ x∧x≤1:=exponent_bound es xs
  have hl:(exponents es xs).length=es.length:=by simp [exponents]
  rw [←hl,unpack_signed _ hv,canon_loss]
  split_ifs <;> simp [HuckelVectorCertificate68.loss_neg]
theorem verified_direct (θ:Fin n→Fin n→ℝ) (opts:Fin n→List (Fin n)) (es:List (Fin n×Fin n)) (k:ℕ)
    (hn:∀ i,(opts i).Nodup) (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual (directDecoded opts es k) as,0≤ p.2):
    0≤ eval (fun w=>loss (vecPhase θ es w)) (coeffRows opts es k):=by
  rw [←eval_fast _ _ _ _ hn,←bitRows_eq,←eval_direct]
  exact verified_coeff θ es _ as hA hR
end HuckelDirectRows72
end

noncomputable section
open scoped BigOperators
open HuckelGramEnum74 HuckelGramAllRows73 HuckelGramVector73 HuckelGramFixed73 HuckelGramLoss73 HuckelFastEnum69 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelAssignmentPerm68 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60 HuckelFastSign69 HuckelWeightedEnum72
namespace HuckelGramPacked74
variable {n r:ℕ}
lemma signedPack_sumVec (rad m:ℕ) (xs:List (List ℤ)) (h:∀ x∈xs,x.length=m):
    HuckelWidePack74.signedPack rad (sumVec m xs)=(xs.map (HuckelWidePack74.signedPack rad)).sum:=by
  induction xs with
  | nil=>simp [sumVec,HuckelWidePack74.signedPack_zero]
  | cons x xs ih=>
    rw [sumVec,HuckelWidePack74.signedPack_add _ _ _ (by rw [h x (by simp),sumVec_length _ _ (fun y hy=>h y (by simp [hy]))]),ih (fun y hy=>h y (by simp [hy]))]
    rfl
lemma rowVector_code (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (opts:Fin r→List (Fin r)) (xs:List (Fin r)) (hl:xs.length=r):
    rowWeight (fun i j=>HuckelWidePack74.signedPack r (w i j)) (rows r opts) xs=
      HuckelWidePack74.signedPack r (rowVector es w xs):=by
  rw [HuckelEdgeWeight72.rowWeight_fin _ _ _ hl,rowVector,signedPack_sumVec _ _ _ (by
    intro v hv;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hv;exact hw _ _)]
  simp only [List.map_map,Function.comp_def]
  rw [←List.sum_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]
lemma sumVec_bound (m:ℕ) (xs:List (List ℤ)) (hl:∀ x∈xs,x.length=m)
    (hb:∀ x∈xs,∀ z∈x,-1≤ z∧z≤1):∀ z∈sumVec m xs,-(xs.length:ℤ)≤ z∧z≤(xs.length:ℤ):=by
  induction xs with
  | nil=>
    intro z hz
    have hzero:z=0:=(List.mem_replicate.mp hz).2
    simp [hzero]
  | cons x xs ih=>
    intro z hz
    have hlen:=(hl x (by simp))
    have htail:=sumVec_length m xs (fun y hy=>hl y (by simp [hy]))
    have hmem:z∈List.zipWith (·+·) x (sumVec m xs):=hz
    obtain ⟨i,hi,hz'⟩:=List.mem_iff_getElem.mp hmem
    have h1:i<x.length:=by simpa [List.length_zipWith,hlen,htail] using hi
    have h2:i<(sumVec m xs).length:=by simpa [List.length_zipWith,hlen,htail] using hi
    have he:z=x[i]'h1+(sumVec m xs)[i]'h2:=by
      rw [←hz'];simp
    have hB:=hb x (by simp) x[i] (List.getElem_mem _)
    have hT:=ih (fun y hy=>hl y (by simp [hy])) (fun y hy=>hb y (by simp [hy])) (sumVec m xs)[i] (List.getElem_mem _)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega
lemma rowVector_bound (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (hb:∀ i j,∀ z∈w i j,-1≤ z∧z≤1) (xs:List (Fin r)):
    ∀ z∈rowVector es w xs,-(r:ℤ)≤ z∧z≤(r:ℤ):=by
  intro z hz
  have h:=sumVec_bound es.length ((List.finRange r).map (fun i=>w i (readAt xs i)))
    (by intro v hv;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv;exact hw _ _)
    (by intro v hv;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv;exact hb _ _) z hz
  simpa using h
lemma diagWeights_rows (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (xs:List (Fin r)) (hl:xs.length=r):
    diagWeights d (rows r opts) xs=(fixedList xs).map d:=by
  have hzip:(rows r opts).zip xs=(List.finRange r).map (fun i=>((i,opts i),readAt xs i)):=by
    apply List.ext_getElem
    · simp [rows,hl]
    · intro i h1 h2
      have hi:i<xs.length:=by simpa [rows,hl] using h1
      simp [rows,readAt,List.getElem?_eq_getElem hi]
  unfold diagWeights fixedList
  rw [hzip,List.filterMap_map]
  change List.filterMap (fun i=>if i=readAt xs i then some (d i) else none) (List.finRange r)=_
  induction List.finRange r with
  | nil=>rfl
  | cons i l ih=>
    by_cases h:i=readAt xs i
    · have h':readAt xs i=i:=h.symm
      have hdec:decide (readAt xs i=i)=true:=decide_eq_true h'
      simp [List.filterMap_cons,if_pos h,hdec,ih]
    · have h':readAt xs i≠i:=Ne.symm h
      have hdec:decide (readAt xs i=i)=false:=decide_eq_false h'
      simp [List.filterMap_cons,if_neg h,hdec,ih]
def raw (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ):List (ℕ×ℤ×ℤ×List ℕ):=
  gramEnum d (fun i j=>HuckelWidePack74.signedPack r (w i j)) (decorate (rows r opts)) 0 (mask (List.finRange r)) [] 0 0 1 []
def packRows (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):Table ℕ:=
  aggregate ((raw d opts es w).map (fun p=>(p.2.1.natAbs,p.2.2.1*((if p.1≤ k then eSym p.2.2.2 (k-p.1) else 0:ℕ):ℤ))))
def decoded (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):Table (List ℤ):=
  (packRows d opts es w k).map (fun p=>(canon (HuckelWidePack74.unpack r es.length (HuckelWidePack74.offset r es.length+p.1)),p.2))
lemma eval_packed (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (hb:∀ i j,∀ z∈w i j,-1≤ z∧z≤1)
    (θ:Fin n→Fin n→ℝ) (k:ℕ):eval (fun v=>loss (vecPhase θ es v)) (decoded d opts es w k)=
      eval (fun v=>loss (vecPhase θ es v)) (allRows opts d es w k):=by
  have he:eval (fun v=>loss (vecPhase θ es v)) (decoded d opts es w k)=
      eval (fun x=>loss (vecPhase θ es (HuckelWidePack74.unpack r es.length (HuckelWidePack74.offset r es.length+x)))) (packRows d opts es w k):=by
    simp [decoded,eval,List.map_map,Function.comp_def,canon_loss]
  rw [he,packRows,eval_aggregate,raw]
  have hbase:gramEnum d (fun i j=>HuckelWidePack74.signedPack r (w i j)) (decorate (rows r opts)) 0 (mask (List.finRange r)) [] 0 0 1 []=
    (allAssignments opts).map (fun xs=>(moved (rows r opts) xs,rowWeight (fun i j=>HuckelWidePack74.signedPack r (w i j)) (rows r opts) xs,listSign xs,diagWeights d (rows r opts) xs)):=by
    rw [show 0=mask ([]:List (Fin r)) by rfl]
    rw [show (1:ℤ)=listSign ([]:List (Fin r)) by rfl,gramEnum_eq,HuckelDirectRows72.decorate_rows,bitEnum_eq]
    simp [allAssignments,mask]
  rw [hbase];unfold allRows eval
  simp only [List.map_map,Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro xs hx
  simp only [Function.comp_apply]
  have hl:xs.length=r:=by
    obtain ⟨hv,_,_⟩:=(mem_fast _ _ _ _ _).mp hx
    simpa [rows] using valid_length _ _ _ hv
  rw [rowVector_code es w hw opts xs hl,diagWeights_rows d opts xs hl]
  have hlen:(rowVector es w xs).length=es.length:=sumVec_length _ _ (by intro v hv;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv;exact hw _ _)
  rw [←hlen,HuckelWidePack74.unpack_signed _ _ (rowVector_bound es w hw hb xs),canon_loss]
  unfold listFixedCoeff
  split_ifs <;> simp [HuckelVectorCertificate68.loss_neg]
theorem verified_packedGram (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (hb:∀ i j,∀ z∈w i j,-1≤ z∧z≤1) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ)
    (as:List (Allocation (List ℤ))) (hA:∀ a∈as,validAlloc es.length a)
    (hR:∀ p∈residual (decoded d opts es w k) as,0≤ p.2):
    0≤ lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  rw [←eval_allRows A opts hopts hn d θ es w hw z hz hdiag k,←eval_packed d opts es w hw hb θ k]
  exact verified_coeff θ es _ as hA hR
end HuckelGramPacked74
end

noncomputable section
open HuckelGramPacked74 HuckelGramFixed73 HuckelAssignmentTable68 HuckelAssignmentCert68 HuckelCoefficientTable68 HuckelEdgePhase68 HuckelThreeHex60
open HuckelGramPolyBase77 HuckelGramPolyAgg77
namespace HuckelGramPolyPacked77
variable {n r:ℕ}
lemma elemSym_eq (ds:List ℕ) (k:ℕ):elemSym ds k=eSym ds k:=by
  induction ds generalizing k with
  | nil=>cases k <;> rfl
  | cons x xs ih=>cases k with
    | zero=>rfl
    | succ k=>rw [elemSym,eSym,ih,ih]
lemma coefAt_rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ) (k:ℕ):
    coefAt (rowPoly m sg ds) k=sg*((if m≤ k then eSym ds (k-m) else 0:ℕ):ℤ):=by
  rw [HuckelGramPolyBase77.coefAt_rowPoly,elemSym_eq]
lemma addN_eq (j:ℕ) (v:ℤ) (t:NTable):addN j v t=add j v t:=by
  induction t with
  | nil=>rfl
  | cons p t ih=>
    rcases p with ⟨i,w⟩
    by_cases h:j=i <;> simp [addN,add,h,ih]
lemma aggN_eq (t:NTable):aggN t=aggregate t:=by
  have he:(fun (a:NTable) (p:ℕ×ℤ)=>addN p.1 p.2 a)=(fun a p=>add p.1 p.2 a):=by
    funext a p
    exact addN_eq p.1 p.2 a
  rw [aggN,aggregate,he]
def packedPoly (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ):PTable:=
  polyAgg ((raw d opts es w).map (fun p=>(p.2.1.natAbs,rowPoly p.1 p.2.2.1 p.2.2.2)))
lemma select_packedPoly (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):
    select k (packedPoly d opts es w)=packRows d opts es w k:=by
  rw [packedPoly,select_polyAgg,aggN_eq,packRows,select,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [Function.comp_def,coefAt_rowPoly]
def decodePoly (es:List (Fin n×Fin n)) (rad:ℕ) (t:PTable) (k:ℕ):Table (List ℤ):=
  (select k t).map (fun p=>(canon (HuckelWidePack74.unpack rad es.length (HuckelWidePack74.offset rad es.length+p.1)),p.2))
lemma decodePoly_eq (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ) (k:ℕ):
    decodePoly es r (packedPoly d opts es w) k=decoded d opts es w k:=by
  unfold decodePoly decoded
  rw [select_packedPoly]
end HuckelGramPolyPacked77
end

section
open HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPacked74
open HuckelGramEnum74 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelAssignmentPerm68
namespace HuckelGramPolyFast78
variable {n r:ℕ}
def fast (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):PTable:=
  polyAgg ((gramEnum d code rs 0 req [] 0 0 1 []).map (fun p=>(p.2.1.natAbs,rowPoly p.1 p.2.2.1 p.2.2.2)))
theorem packed_eq (d:Fin r→ℕ) (opts:Fin r→List (Fin r)) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (hc:∀ i j,code i j=HuckelWidePack74.signedPack r (w i j))
    (hr:rs=decorate (rows r opts)) (hq:req=mask (List.finRange r)):
    packedPoly d opts es w=fast d code rs req:=by
  have hcode:code=(fun i j=>HuckelWidePack74.signedPack r (w i j)):=funext (fun i=>funext (hc i))
  rw [hcode,hr,hq]
  rfl
end HuckelGramPolyFast78
end

section
open HuckelGramEnum74 HuckelAssignmentEnum68 HuckelBitEnum70
namespace HuckelGramEnumBounds78
variable {n:ℕ}
lemma signAbs (pre:List (Fin n)) (x:Fin n):
    ((pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod).natAbs=1:=by
  induction pre with
  | nil=>rfl
  | cons y ys ih=>
    simp only [List.map_cons,List.prod_cons,Int.natAbs_mul,ih,mul_one]
    split <;> decide
theorem shape (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (D:ℕ) (hd:∀ i,d i≤ D) (used req:ℕ) (pre:List (Fin n)) (m:ℕ) (v s:ℤ) (ds:List ℕ)
    (hs:s.natAbs=1) (hds:∀ x∈ds,x≤ D) (p:ℕ×ℤ×ℤ×List ℕ)
    (hp:p∈gramEnum d w rs used req pre m v s ds):
    p.1+p.2.2.2.length=m+ds.length+rs.length ∧ p.2.2.1.natAbs=1 ∧ ∀ x∈p.2.2.2,x≤ D:=by
  induction rs generalizing used req pre m v s ds with
  | nil=>
    by_cases h:req=0
    · simp [gramEnum,h] at hp
      subst p
      exact ⟨by simp,hs,hds⟩
    · simp [gramEnum,h] at hp
  | cons q rs ih=>
    rcases q with ⟨⟨i,o⟩,suffix⟩
    by_cases h:req &&& suffix≠req
    · simp [gramEnum,h] at hp
    · simp only [gramEnum,h,if_false,List.mem_flatMap] at hp
      obtain ⟨x,_,hx⟩:=hp
      have hs':(s*(pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod).natAbs=1:=by
        rw [Int.natAbs_mul,hs,signAbs]
      have hds':∀ y∈ds++(if i=x then [d i] else []),y≤ D:=by
        intro y hy
        rcases List.mem_append.mp hy with hy|hy
        · exact hds y hy
        · by_cases he:i=x
          · subst x
            simp at hy
            subst y
            exact hd i
          · simp [he] at hy
      have hrec:=ih _ _ _ _ _ _ _ hs' hds' hx
      refine ⟨?_,hrec.2⟩
      rw [hrec.1]
      by_cases he:i=x <;> simp [changeCost,he] <;> omega
lemma flatMap_length_le {A B:Type*} (l:List A) (f:A→List B) (M:ℕ)
    (h:∀ x∈l,(f x).length≤ M):(l.flatMap f).length≤ l.length*M:=by
  induction l with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega
theorem len (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (B:ℕ) (hB:∀ p∈rs,p.1.2.length≤ B)
    (used req:ℕ) (pre:List (Fin n)) (m:ℕ) (v s:ℤ) (ds:List ℕ):
    (gramEnum d w rs used req pre m v s ds).length≤ B^rs.length:=by
  induction rs generalizing used req pre m v s ds with
  | nil=>by_cases h:req=0 <;> simp [gramEnum,h]
  | cons q rs ih=>
    rcases q with ⟨⟨i,o⟩,suffix⟩
    by_cases h:req &&& suffix≠req
    · simp [gramEnum,h]
    · simp only [gramEnum,h,if_false,List.length_cons,pow_succ']
      apply le_trans (flatMap_length_le _ _ (B^rs.length) _)
      · exact Nat.mul_le_mul_right _ (le_trans (List.length_filter_le _ _) (hB ((i,o),suffix) (by simp)))
      · intro x _
        exact ih (fun p hp=>hB p (by simp [hp])) _ _ _ _ _ _ _
end HuckelGramEnumBounds78
end

section
open HuckelGramPolyBase77 HuckelGramPolyAgg77
namespace HuckelGramPolyScalarBase78
def enc (B:ℤ):Poly→ℤ
  | []=>0
  | x::xs=>x+B*enc B xs
lemma enc_addPad (B:ℤ) (p q:Poly):enc B (addPad p q)=enc B p+enc B q:=by
  induction p generalizing q with
  | nil=>simp [addPad,enc]
  | cons x xs ih=>
    cases q with
    | nil=>simp [addPad,enc]
    | cons y ys=>simp only [addPad,enc,ih];ring
lemma enc_scale (B c:ℤ) (p:Poly):enc B (p.map (c*·))=c*enc B p:=by
  induction p with
  | nil=>simp [enc]
  | cons x xs ih=>simp only [List.map_cons,enc,ih];ring
lemma enc_shift (B:ℤ) (m:ℕ) (p:Poly):enc B (List.replicate m 0++p)=B^m*enc B p:=by
  induction m with
  | zero=>simp
  | succ m ih=>simp only [List.replicate_succ,List.cons_append,enc,zero_add,ih,pow_succ];ring
def fixedEnc (B:ℤ):List ℕ→ℤ
  | []=>1
  | d::ds=>(1+B*(d:ℤ))*fixedEnc B ds
lemma enc_fixedPoly (B:ℤ) (ds:List ℕ):enc B (fixedPoly ds)=fixedEnc B ds:=by
  induction ds with
  | nil=>simp [enc,fixedPoly,fixedEnc]
  | cons d ds ih=>
    rw [fixedPoly,enc_addPad,enc,enc_scale,ih,fixedEnc]
    ring
lemma enc_rowPoly (B:ℤ) (m:ℕ) (sg:ℤ) (ds:List ℕ):
    enc B (rowPoly m sg ds)=B^m*sg*fixedEnc B ds:=by
  rw [rowPoly,enc_shift,enc_scale,enc_fixedPoly]
  ring
def encTable (B:ℤ) (t:PTable):NTable:=t.map (fun p=>(p.1,enc B p.2))
lemma encTable_addP (B:ℤ) (j:ℕ) (p:Poly) (t:PTable):
    encTable B (addP j p t)=addN j (enc B p) (encTable B t):=by
  induction t with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨i,q⟩
    by_cases h:j=i
    · simp [encTable,addP,addN,h,enc_addPad]
    · simp only [addP,h,if_false]
      change (i,enc B q)::encTable B (addP j p xs)=_
      rw [ih]
      simp [encTable,addN,h]
lemma encTable_fold (B:ℤ) (t acc:PTable):
    encTable B (t.foldl (fun a p=>addP p.1 p.2 a) acc)=
      (encTable B t).foldl (fun a p=>addN p.1 p.2 a) (encTable B acc):=by
  induction t generalizing acc with
  | nil=>rfl
  | cons p t ih=>
    rw [List.foldl_cons,ih,encTable_addP]
    rfl
lemma encTable_polyAgg (B:ℤ) (t:PTable):encTable B (polyAgg t)=aggN (encTable B t):=encTable_fold B t []
end HuckelGramPolyScalarBase78
end

section
open HuckelGramPolyBase77 HuckelGramPolyAgg77
namespace HuckelGramPolyBound78
def mass (p:Poly):ℕ:=(p.map Int.natAbs).sum
lemma mass_nil : mass []=0:=rfl
lemma mass_cons (x:ℤ) (xs:Poly):mass (x::xs)=x.natAbs+mass xs:=rfl
lemma abs_le_mass (x:ℤ) (p:Poly) (h:x∈p):x.natAbs≤ mass p:=by
  induction p with
  | nil=>simp at h
  | cons y ys ih=>
    rcases List.mem_cons.mp h with he|hm
    · subst y;rw [mass_cons];omega
    · rw [mass_cons];have hh:=ih hm;omega
lemma mass_addPad (p q:Poly):mass (addPad p q)≤ mass p+mass q:=by
  induction p generalizing q with
  | nil=>simp [addPad,mass]
  | cons x xs ih=>
    cases q with
    | nil=>simp [addPad,mass]
    | cons y ys=>
      simp only [addPad,mass_cons]
      have h:=Int.natAbs_add_le x y
      have hh:=ih ys
      omega
lemma mass_scale (c:ℤ) (p:Poly):mass (p.map (c*·))=c.natAbs*mass p:=by
  induction p with
  | nil=>simp [mass]
  | cons x xs ih=>simp only [List.map_cons,mass_cons,Int.natAbs_mul,ih,Nat.mul_add]
lemma mass_shift (m:ℕ) (p:Poly):mass (List.replicate m 0++p)=mass p:=by
  induction m with
  | zero=>simp
  | succ m ih=>simp [List.replicate_succ,mass_cons,ih]
def weightBound : List ℕ→ℕ
  | []=>1
  | x::xs=>(1+x)*weightBound xs
lemma mass_fixedPoly (ds:List ℕ):mass (fixedPoly ds)≤ weightBound ds:=by
  induction ds with
  | nil=>decide
  | cons d ds ih=>
    rw [fixedPoly]
    apply le_trans (mass_addPad _ _)
    rw [mass_cons,mass_scale,weightBound]
    simp only [Int.natAbs_zero,zero_add,Int.natAbs_natCast]
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ ih)
lemma mass_rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ):
    mass (rowPoly m sg ds)≤ sg.natAbs*weightBound ds:=by
  rw [rowPoly,mass_shift,mass_scale]
  exact Nat.mul_le_mul_left _ (mass_fixedPoly ds)
lemma weightBound_le (ds:List ℕ) (D:ℕ) (h:∀ x∈ds,x≤ D):weightBound ds≤(1+D)^ds.length:=by
  induction ds with
  | nil=>simp [weightBound]
  | cons x xs ih=>
    rw [weightBound,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (by have :=h x (by simp);omega) (ih (fun y hy=>h y (by simp [hy])))
def total (t:PTable):ℕ:=(t.map (fun p=>mass p.2)).sum
lemma total_addP (j:ℕ) (p:Poly) (t:PTable):total (addP j p t)≤ mass p+total t:=by
  induction t with
  | nil=>simp [addP,total]
  | cons x xs ih=>
    rcases x with ⟨i,q⟩
    by_cases h:j=i
    · simp only [addP,h,if_pos,total,List.map_cons,List.sum_cons]
      have hh:=mass_addPad q p
      omega
    · simp only [addP,h,if_false,total,List.map_cons,List.sum_cons] at *
      omega
lemma total_fold (t acc:PTable):total (t.foldl (fun a p=>addP p.1 p.2 a) acc)≤ total t+total acc:=by
  induction t generalizing acc with
  | nil=>simp [total]
  | cons p t ih=>
    rw [List.foldl_cons]
    have h:=ih (addP p.1 p.2 acc)
    have hh:=total_addP p.1 p.2 acc
    simp only [total,List.map_cons,List.sum_cons] at *
    omega
lemma total_polyAgg (t:PTable):total (polyAgg t)≤ total t:=by
  have h:=total_fold t []
  simpa [polyAgg,total] using h
lemma mass_le_total (p:ℕ×Poly) (t:PTable) (h:p∈t):mass p.2≤ total t:=by
  induction t with
  | nil=>simp at h
  | cons q qs ih=>
    rcases List.mem_cons.mp h with he|hm
    · subst q;simp [total]
    · have hh:=ih hm;simp only [total,List.map_cons,List.sum_cons] at *;omega
lemma total_le_of_each (t:PTable) (B:ℕ) (h:∀ p∈t,mass p.2≤ B):total t≤ t.length*B:=by
  induction t with
  | nil=>simp [total]
  | cons p t ih=>
    have hp:=h p (by simp)
    have ht:=ih (fun q hq=>h q (by simp [hq]))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul] at *
    omega
lemma length_addPad (p q:Poly): (addPad p q).length=max p.length q.length:=by
  induction p generalizing q with
  | nil=>simp [addPad]
  | cons x xs ih=>cases q with
    | nil=>simp [addPad]
    | cons y ys=>simp only [addPad,List.length_cons,ih];omega
lemma length_fixedPoly (ds:List ℕ):(fixedPoly ds).length=ds.length+1:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>simp [fixedPoly,length_addPad,ih]
lemma length_rowPoly (m:ℕ) (sg:ℤ) (ds:List ℕ):(rowPoly m sg ds).length=m+ds.length+1:=by
  simp [rowPoly,length_fixedPoly,Nat.add_assoc]
def allLen (n:ℕ) (t:PTable):Prop:=∀ p∈t,p.2.length=n
lemma allLen_addP (n j:ℕ) (p:Poly) (t:PTable) (hp:p.length=n) (ht:allLen n t):
    allLen n (addP j p t):=by
  induction t with
  | nil=>simp [allLen,addP,hp]
  | cons x xs ih=>
    rcases x with ⟨i,q⟩
    have hq:=ht (i,q) (by simp)
    have hxs:allLen n xs:=fun a ha=>ht a (by simp [ha])
    by_cases h:j=i
    · intro a ha
      simp only [addP,h,if_pos,List.mem_cons] at ha
      rcases ha with rfl|ha
      · simp [length_addPad,hp,hq]
      · exact hxs a ha
    · intro a ha
      simp only [addP,h,if_false,List.mem_cons] at ha
      rcases ha with rfl|ha
      · exact hq
      · exact ih hxs a ha
lemma allLen_fold (n:ℕ) (t acc:PTable) (ht:allLen n t) (ha:allLen n acc):
    allLen n (t.foldl (fun a p=>addP p.1 p.2 a) acc):=by
  induction t generalizing acc with
  | nil=>exact ha
  | cons p t ih=>
    rw [List.foldl_cons]
    exact ih _ (fun q hq=>ht q (by simp [hq])) (allLen_addP n p.1 p.2 acc (ht p (by simp)) ha)
lemma allLen_polyAgg (n:ℕ) (t:PTable) (ht:allLen n t):allLen n (polyAgg t):=
  allLen_fold n t [] ht (by simp [allLen])
end HuckelGramPolyBound78
end

section
open HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyScalarBase78 HuckelGramPolyBound78
open HuckelGramPolyFast78 HuckelGramEnum74 HuckelAssignmentEnum68
namespace HuckelGramPolyScalar78
variable {r:ℕ}
lemma enc_eq (rad:ℕ) (p:Poly):enc (HuckelWidePack74.base rad:ℤ) p=HuckelWidePack74.signedPack rad p:=by
  induction p with
  | nil=>rfl
  | cons x xs ih=>simp [enc,HuckelWidePack74.signedPack,ih]
def bounded (rad:ℕ) (t:PTable):Prop:=∀ p∈t,∀ x∈p.2,-(rad:ℤ)≤ x∧x≤(rad:ℤ)
lemma enc_inj (rad:ℕ) (p q:Poly) (hl:p.length=q.length)
    (hp:∀ x∈p,-(rad:ℤ)≤ x∧x≤(rad:ℤ)) (hq:∀ x∈q,-(rad:ℤ)≤ x∧x≤(rad:ℤ))
    (he:enc (HuckelWidePack74.base rad:ℤ) p=enc (HuckelWidePack74.base rad:ℤ) q):p=q:=by
  rw [enc_eq,enc_eq] at he
  have h1:=HuckelWidePack74.signed_offset_pack rad p hp
  have h2:=HuckelWidePack74.signed_offset_pack rad q hq
  rw [hl,he] at h1
  have hh:HuckelWidePack74.pack rad p=HuckelWidePack74.pack rad q:=by omega
  rw [←HuckelWidePack74.unpack_pack rad p hp,hl,hh,HuckelWidePack74.unpack_pack rad q hq]
lemma table_inj (rad N:ℕ) (a b:PTable) (ha:allLen N a) (hb:allLen N b)
    (hba:bounded rad a) (hbb:bounded rad b)
    (he:encTable (HuckelWidePack74.base rad:ℤ) a=encTable (HuckelWidePack74.base rad:ℤ) b):a=b:=by
  induction a generalizing b with
  | nil=>cases b <;> simp_all [encTable]
  | cons p a ih=>
    cases b with
    | nil=>simp [encTable] at he
    | cons q b=>
      have hpa:=ha p (by simp)
      have hqb:=hb q (by simp)
      have hpba:=hba p (by simp)
      have hqbb:=hbb q (by simp)
      simp only [encTable,List.map_cons,List.cons.injEq,Prod.mk.injEq] at he
      have hs:p.2=q.2:=enc_inj rad p.2 q.2 (hpa.trans hqb.symm) hpba hqbb he.1.2
      have hk:p=q:=Prod.ext he.1.1 hs
      have ht:a=b:=ih b (fun x hx=>ha x (by simp [hx])) (fun x hx=>hb x (by simp [hx]))
        (fun x hx=>hba x (by simp [hx])) (fun x hx=>hbb x (by simp [hx])) he.2
      rw [hk,ht]
def rawPre (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):List (ℕ×ℤ×ℤ×List ℕ):=
  gramEnum d code rs 0 req [] 0 0 1 []
def rowsPre (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):PTable:=
  (rawPre d code rs req).map (fun p=>(p.2.1.natAbs,rowPoly p.1 p.2.2.1 p.2.2.2))
def scalarFast (B:ℤ) (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):NTable:=
  aggN ((rawPre d code rs req).map (fun p=>(p.2.1.natAbs,B^p.1*p.2.2.1*fixedEnc B p.2.2.2)))
lemma enc_fast (B:ℤ) (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ):
    encTable B (fast d code rs req)=scalarFast B d code rs req:=by
  rw [fast,encTable_polyAgg,scalarFast,encTable,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [enc_rowPoly]
lemma pre_len (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (D:ℕ) (hd:∀ i,d i≤ D) (hr:rs.length=r):allLen (r+1) (rowsPre d code rs req):=by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  have h:=HuckelGramEnumBounds78.shape d code rs D hd 0 req [] 0 0 1 [] (by decide) (by simp) q hq
  rw [length_rowPoly]
  simp at h
  omega
lemma pre_mass (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (B D:ℕ) (hd:∀ i,d i≤ D) (hr:rs.length=r) (hb:∀ p∈rs,p.1.2.length≤ B):
    total (rowsPre d code rs req)≤ B^r*(1+D)^r:=by
  have hlen:(rowsPre d code rs req).length≤ B^r:=by
    unfold rowsPre rawPre
    rw [List.length_map]
    have hh:=HuckelGramEnumBounds78.len d code rs B hb 0 req [] 0 0 1 []
    simpa only [hr] using hh
  apply le_trans (total_le_of_each _ ((1+D)^r) _)
  · exact Nat.mul_le_mul_right _ hlen
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
    have h:=HuckelGramEnumBounds78.shape d code rs D hd 0 req [] 0 0 1 [] (by decide) (by simp) q hq
    have hds:q.2.2.2.length≤ r:=by simp at h;omega
    apply le_trans (mass_rowPoly _ _ _)
    rw [h.2.1,one_mul]
    exact le_trans (weightBound_le _ _ h.2.2) (Nat.pow_le_pow_right (by omega) hds)
theorem certified (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (B D:ℕ) (hd:∀ i,d i≤ D) (hr:rs.length=r) (hb:∀ p∈rs,p.1.2.length≤ B)
    (expected:PTable) (heLen:allLen (r+1) expected)
    (heBound:bounded (B^r*(1+D)^r) expected)
    (he:scalarFast (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) d code rs req=
      encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) expected):
    fast d code rs req=expected:=by
  have hfast:fast d code rs req=polyAgg (rowsPre d code rs req):=rfl
  have haLen:allLen (r+1) (fast d code rs req):=by
    rw [hfast]
    exact allLen_polyAgg _ _ (pre_len d code rs req D hd hr)
  have haBound:bounded (B^r*(1+D)^r) (fast d code rs req):=by
    rw [hfast]
    intro p hp x hx
    have h1:=abs_le_mass x p.2 hx
    have h2:=mass_le_total p _ hp
    have h3:=total_polyAgg (rowsPre d code rs req)
    have h4:=pre_mass d code rs req B D hd hr hb
    omega
  have haEnc:encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) (fast d code rs req)=
      encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) expected:=by
    rw [enc_fast]
    exact he
  exact table_inj (B^r*(1+D)^r) (r+1) _ _ haLen heLen haBound heBound haEnc
end HuckelGramPolyScalar78
end

noncomputable section
open HuckelCoefficientTable68
namespace HuckelTableRel105
variable {K J:Type*} [DecidableEq K] [DecidableEq J]
def support (t:Table K) : List K:=t.map Prod.fst
def Related (a b:Table K):Prop:=
  (∀ f:K→ℝ,eval f a=eval f b)∧∀ k:K,k∈support a↔k∈support b
lemma rel_refl (t:Table K):Related t t:=⟨fun _=>rfl,fun _=>Iff.rfl⟩
lemma rel_symm {a b:Table K} (h:Related a b):Related b a:=⟨fun f=>(h.1 f).symm,fun k=>(h.2 k).symm⟩
lemma rel_trans {a b c:Table K} (h:Related a b) (h':Related b c):Related a c:=
  ⟨fun f=>(h.1 f).trans (h'.1 f),fun k=>(h.2 k).trans (h'.2 k)⟩
lemma rel_append {a a' b b':Table K} (ha:Related a a') (hb:Related b b'):Related (a++b) (a'++b'):=by
  refine ⟨?_,?_⟩
  · intro f;rw [eval_append,eval_append,ha.1,hb.1]
  · intro k
    have e (x y:Table K):support (x++y)=support x++support y:=by simp [support]
    rw [e,e,List.mem_append,List.mem_append,ha.2 k,hb.2 k]
def shiftScale (g:K→J) (c:ℤ) (t:Table K):Table J:=t.map (fun p=>(g p.1,c*p.2))
lemma eval_shiftScale (g:K→J) (c:ℤ) (t:Table K) (f:J→ℝ):
    eval f (shiftScale g c t)=(c:ℝ)*eval (f∘g) t:=by
  induction t with
  | nil=>simp [shiftScale,eval]
  | cons p t ih=>
    simp only [shiftScale,List.map_cons,eval,List.sum_cons,Int.cast_mul,Function.comp_apply] at *
    rw [ih]
    ring
lemma rel_shiftScale (g:K→J) (c:ℤ) {a b:Table K} (h:Related a b):Related (shiftScale g c a) (shiftScale g c b):=by
  refine ⟨?_,?_⟩
  · intro f;rw [eval_shiftScale,eval_shiftScale,h.1]
  · intro j
    have eq (t:Table K):j∈support (shiftScale g c t)↔∃ k∈support t,g k=j:=by
      simp [support,shiftScale,List.mem_map,List.map_map,Function.comp_def]
    rw [eq,eq]
    exact exists_congr (fun k=>and_congr_left (fun _=>h.2 k))
lemma support_add (k q:K) (v:ℤ) (t:Table K):
    q∈support (add k v t)↔q=k∨q∈support t:=by
  induction t with
  | nil=>simp [add,support]
  | cons p t ih=>
    obtain ⟨a,b⟩:=p
    by_cases h:k=a
    · subst k;simp [add,support]
    · simp only [add,h,if_false]
      change (q∈a::support (add k v t)) ↔ q=k∨q∈a::support t
      simp only [List.mem_cons,ih]
      tauto
lemma support_fold (xs t:Table K) (q:K):
    q∈support (xs.foldl (fun t p=>add p.1 p.2 t) t)↔q∈support xs∨q∈support t:=by
  induction xs generalizing t with
  | nil=>simp [support]
  | cons p xs ih=>
    rw [List.foldl_cons,ih,support_add]
    simp [support,or_assoc,or_left_comm]
theorem rel_aggregate (t:Table K):Related (aggregate t) t:=by
  refine ⟨fun f=>eval_aggregate f t,?_⟩
  intro k
  rw [aggregate,support_fold]
  simp [support]
lemma keys_nodup_add (k:K) (c:ℤ) (t:Table K) (h:(support t).Nodup):
    (support (add k c t)).Nodup:=by
  induction t with
  | nil=>simp [add,support]
  | cons p t ih=>
    obtain ⟨a,b⟩:=p
    have hh: a∉support t∧(support t).Nodup:=by simpa [support] using h
    by_cases he:k=a
    · subst k;simpa [add,support] using h
    · simp only [add,he,if_false]
      change (a::support (add k c t)).Nodup
      exact List.nodup_cons.mpr ⟨fun ha=> (support_add k a c t).mp ha |>.elim (fun hab=>he hab.symm) hh.1,ih hh.2⟩
lemma keys_nodup_fold (xs t:Table K) (h:(support t).Nodup):
    (support (xs.foldl (fun t p=>add p.1 p.2 t) t)).Nodup:=by
  induction xs generalizing t with
  | nil=>exact h
  | cons p xs ih=>exact ih _ (keys_nodup_add p.1 p.2 t h)
theorem keys_nodup_aggregate (t:Table K):(support (aggregate t)).Nodup:=keys_nodup_fold t [] (by simp [support])
lemma eval_indicator_zero (t:Table K) (k:K) (h:k∉support t):
    eval (fun x=>if x=k then 1 else 0) t=0:=by
  induction t with
  | nil=>simp [eval]
  | cons p t ih=>
    have hp:p.1≠k:=fun he=>h (by
      change k∈p.1::support t
      exact List.mem_cons.mpr (Or.inl he.symm))
    have ht:k∉support t:=fun hm=>h (by
      change k∈p.1::support t
      exact List.mem_cons_of_mem _ hm)
    change (p.2:ℝ)*(if p.1=k then 1 else 0)+eval (fun x=>if x=k then 1 else 0) t=0
    rw [if_neg hp,mul_zero,zero_add,ih ht]
lemma eval_indicator_single (t:Table K) (p:K×ℤ) (hp:p∈t) (hn:(support t).Nodup):
    eval (fun x=>if x=p.1 then 1 else 0) t=(p.2:ℝ):=by
  induction t with
  | nil=>simp at hp
  | cons q t ih=>
    have hh:q.1∉support t∧(support t).Nodup:=by simpa [support] using hn
    rcases List.mem_cons.mp hp with rfl|hp'
    · change (p.2:ℝ)*(if p.1=p.1 then 1 else 0)+eval (fun x=>if x=p.1 then 1 else 0) t=_
      rw [if_pos rfl,mul_one,eval_indicator_zero t p.1 hh.1,add_zero]
    · have hne:q.1≠p.1:=fun he=>hh.1 (he.symm ▸ List.mem_map.mpr ⟨p,hp',rfl⟩)
      change (q.2:ℝ)*(if q.1=p.1 then 1 else 0)+eval (fun x=>if x=p.1 then 1 else 0) t=_
      rw [if_neg hne,mul_zero,zero_add,ih hp' hh.2]
lemma row_nodup (t:Table K) (h:(support t).Nodup):t.Nodup:=by
  induction t with
  | nil=>simp
  | cons p t ih=>
    have hh:p.1∉support t∧(support t).Nodup:=by simpa [support] using h
    exact List.nodup_cons.mpr ⟨fun hp=>hh.1 (List.mem_map.mpr ⟨p,hp,rfl⟩),ih hh.2⟩
lemma rel_mem {a b:Table K} (h:Related a b) (ha:(support a).Nodup) (hb:(support b).Nodup)
    (p:K×ℤ) (hp:p∈a):p∈b:=by
  obtain ⟨q,hq,he⟩:=List.mem_map.mp ((h.2 p.1).mp (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have heq:=h.1 (fun x=>if x=p.1 then 1 else 0)
  rw [eval_indicator_single a p hp ha,←he,eval_indicator_single b q hq hb] at heq
  have hv:p.2=q.2:=by exact_mod_cast heq
  exact (Prod.ext he.symm hv) ▸ hq
theorem rel_perm {a b:Table K} (h:Related a b) (ha:(support a).Nodup) (hb:(support b).Nodup):a.Perm b:=
  (List.perm_ext_iff_of_nodup (row_nodup _ ha) (row_nodup _ hb)).mpr
    (fun p=>⟨rel_mem h ha hb p,rel_mem (rel_symm h) hb ha p⟩)
end HuckelTableRel105
end

section
open HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyAgg77 HuckelGramPolyPacked77
open HuckelGramEnum74 HuckelBitEnum70 HuckelAssignmentEnum68 HuckelCoefficientTable68 HuckelTableRel105
namespace HuckelGramScalarTree105
variable {n:ℕ}
def usedList (n used:ℕ):List (Fin n):=(List.finRange n).filter (fun x=>used.testBit x.val)
def usedSign (used:ℕ) (x:Fin n):ℤ:=((usedList n used).map (fun y=>if y<x then (1:ℤ) else -1)).prod
lemma usedList_perm (pre:List (Fin n)) (used:ℕ) (hn:pre.Nodup) (hm:mask pre=used):
    (usedList n used).Perm pre:=by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hn).mpr
  intro x
  simp [usedList,←hm,mask_mem]
lemma usedSign_eq (pre:List (Fin n)) (used:ℕ) (x:Fin n) (hn:pre.Nodup) (hm:mask pre=used):
    usedSign used x=(pre.map (fun y=>if y<x then (1:ℤ) else -1)).prod:=
  ((usedList_perm pre used hn hm).map _).prod_eq
lemma mask_append_one (pre:List (Fin n)) (x:Fin n):
    mask (pre++[x])=2^x.val|||mask pre:=by
  induction pre with
  | nil=>simp [mask]
  | cons a pre ih=>
    change mask (a :: (pre++[x])) = _
    rw [mask,ih]
    rw [←Nat.lor_assoc,Nat.lor_comm (2^a.val) (2^x.val),Nat.lor_assoc]
    rfl
lemma fixedEnc_append (B:ℤ) (a b:List ℕ):fixedEnc B (a++b)=fixedEnc B a*fixedEnc B b:=by
  induction a with
  | nil=>simp [fixedEnc]
  | cons x a ih=>simp [fixedEnc,ih,mul_assoc]
def factor (B:ℤ) (d:Fin n→ℕ) (i x:Fin n) (used:ℕ):ℤ:=
  usedSign used x*(if i=x then 1+B*d i else B)
def tree (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ):List (Row (Fin n)×ℕ)→ℕ→ℕ→Table ℤ
  | [],_,req=>if req=0 then [(0,1)] else []
  | ((i,o),suffix)::rs,used,req=>
    if req&&&suffix≠req then [] else
    (o.filter (fun x=>!(used.testBit x.val))).flatMap fun x=>
      shiftScale (fun k=>w i x+k) (factor B d i x used) (tree B d w rs (2^x.val|||used) (clear req x))
def scalarProj (B:ℤ) (p:ℕ×ℤ×ℤ×List ℕ):ℤ×ℤ:=(p.2.1,B^p.1*p.2.2.1*fixedEnc B p.2.2.2)
theorem gram_scalar_tree (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (used req:ℕ) (pre:List (Fin n)) (m:ℕ) (v s:ℤ) (ds:List ℕ)
    (hn:pre.Nodup) (hm:mask pre=used):
    (gramEnum d w rs used req pre m v s ds).map (scalarProj B)=
      shiftScale (fun k=>v+k) (B^m*s*fixedEnc B ds) (tree B d w rs used req):=by
  induction rs generalizing used req pre m v s ds with
  | nil=>by_cases h:req=0 <;> simp [gramEnum,tree,h,scalarProj,shiftScale]
  | cons a rs ih=>
    rcases a with ⟨⟨i,o⟩,suffix⟩
    by_cases h:req&&&suffix≠req
    · simp [gramEnum,tree,h,shiftScale]
    · simp only [gramEnum,tree,h,if_false,shiftScale,List.map_flatMap]
      apply List.flatMap_congr
      intro x hx
      have hnot:x∉pre:=by
        have ht:used.testBit x.val=false:=by simpa using (List.mem_filter.mp hx).2
        rwa [←hm,mask_mem,decide_eq_false_iff_not] at ht
      have hnd:(pre++[x]).Nodup:=by
        simp [List.nodup_append,hn]
        intro a ha he
        exact hnot (he ▸ ha)
      have hmask:mask (pre++[x])=2^x.val|||used:=by rw [mask_append_one,hm]
      rw [ih _ _ _ _ _ _ _ hnd hmask]
      unfold shiftScale
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      rcases p with ⟨k,t⟩
      simp only [Function.comp_apply,Prod.mk.injEq]
      constructor
      · ring
      · rw [←usedSign_eq pre used x hn hm, pow_add, fixedEnc_append]
        by_cases hix:i=x
        · simp [factor,changeCost,hix,fixedEnc];ring
        · simp [factor,changeCost,hix,fixedEnc];ring
theorem scalarFast_of_tree (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ)) (req:ℕ):
    scalarFast B d w rs req=aggregate (shiftScale Int.natAbs 1 (tree B d w rs 0 req)):=by
  rw [scalarFast,HuckelGramPolyPacked77.aggN_eq]
  have h:=gram_scalar_tree B d w rs 0 req [] 0 0 1 [] (by simp) (by rfl)
  unfold rawPre at *
  simp [shiftScale,fixedEnc] at h
  change aggregate ((gramEnum d w rs 0 req [] 0 0 1 []).map (fun p=>(p.2.1.natAbs,B^p.1*p.2.2.1*fixedEnc B p.2.2.2)))=_
  have hd:=congrArg (fun t=>shiftScale Int.natAbs 1 t) h
  simp only [shiftScale,List.map_map,Function.comp_def,scalarProj,one_mul] at hd
  rw [hd]
  simp [shiftScale]
end HuckelGramScalarTree105
end

section
open HuckelGramScalarTree105 HuckelTableRel105 HuckelCoefficientTable68
open HuckelAssignmentEnum68 HuckelBitEnum70 HuckelGramPolyScalar78
namespace HuckelGramMemo105
abbrev Key:=ℕ×ℕ
abbrev STable:=Table ℤ
abbrev Layer:=List (Key×STable)
def lookup (k:Key):Layer→Option STable
  | []=>none
  | (j,t)::ss=>if k=j then some t else lookup k ss
lemma lookup_mem (k:Key) (ls:Layer) (t:STable) (h:lookup k ls=some t):(k,t)∈ls:=by
  induction ls with
  | nil=>simp [lookup] at h
  | cons a ss ih=>
    obtain ⟨j,p⟩:=a
    by_cases he:k=j
    · subst j
      have hp:p=t:=by simpa [lookup] using h
      simp [hp]
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup,he] using h))
def build (f:Key→Option STable):List Key→Option Layer
  | []=>some []
  | k::ks=>do
    let a←f k
    let as←build f ks
    pure ((k,a)::as)
lemma build_mem (f:Key→Option STable) (ks:List Key) (ls:Layer) (h:build f ks=some ls):
    ∀ k t,(k,t)∈ls→f k=some t:=by
  induction ks generalizing ls with
  | nil=>simp [build] at h;subst ls;simp
  | cons k ks ih=>
    cases hk:f k with
    | none=>simp [build,hk] at h
    | some a=>
      cases hr:build f ks with
      | none=>simp [build,hk,hr] at h
      | some as=>
        have he:ls=(k,a)::as:=by simpa [build,hk,hr] using h.symm
        subst ls
        intro j t ht
        rcases List.mem_cons.mp ht with he|ht
        · cases he
          exact hk
        · exact ih as hr j t ht

end HuckelGramMemo105
end

section
open HuckelGramMemo105 HuckelTableRel105 HuckelGramScalarTree105 HuckelCoefficientTable68
open HuckelAssignmentEnum68 HuckelBitEnum70 HuckelGramPolyScalar78
namespace HuckelGramMemoTrie106
inductive Index where
  | empty
  | leaf (k:Key) (t:STable)
  | node (l r:Index)
def good (L:Layer):Index→Prop
  | .empty=>True
  | .leaf k t=>(k,t)∈L
  | .node l r=>good L l ∧ good L r
def ins : ℕ→ℕ→Key→STable→Index→Index
  | 0,_,k,t,_=>.leaf k t
  | d+1,j,k,t,old=>
    let (l,r):=match old with
      | .node l r=>(l,r)
      | _=>(.empty,.empty)
    if j%2=0 then .node (ins d (j/2) k t l) r else .node l (ins d (j/2) k t r)
theorem good_ins (L:Layer) (d j:ℕ) (k:Key) (t:STable) (old:Index)
    (h:good L old) (hm:(k,t)∈L):good L (ins d j k t old):=by
  induction d generalizing j old with
  | zero=>exact hm
  | succ d ih=>
    cases old with
    | empty=>
      simp only [ins]
      split <;> exact (by constructor <;> first | exact ih _ _ trivial | trivial)
    | leaf k' t'=>
      simp only [ins]
      split <;> exact (by constructor <;> first | exact ih _ _ trivial | trivial)
    | node l r=>
      simp only [ins]
      split
      · exact ⟨ih _ _ h.1,h.2⟩
      · exact ⟨h.1,ih _ _ h.2⟩
def make (d:ℕ) (L:Layer):Index:=L.foldl (fun idx p=>ins d p.1.1 p.1 p.2 idx) .empty
lemma good_fold (L ls:Layer) (d:ℕ) (idx:Index) (h:good L idx)
    (hs:∀ p∈ls,p∈L):good L (ls.foldl (fun idx p=>ins d p.1.1 p.1 p.2 idx) idx):=by
  induction ls generalizing idx with
  | nil=>exact h
  | cons p ps ih=>
    apply ih
    · exact good_ins _ _ _ _ _ _ h (hs p (by simp))
    · intro q hq;exact hs q (by simp [hq])
lemma make_good (d:ℕ) (L:Layer):good L (make d L):=
  good_fold L L d .empty trivial (fun _ h=>h)
def get (k:Key):ℕ→Index→Option STable
  | _,.empty=>none
  | _,.leaf j t=>if k=j then some t else none
  | j,.node l r=>if j%2=0 then get k (j/2) l else get k (j/2) r
lemma get_mem (L:Layer) (k:Key) (j:ℕ) (idx:Index) (a:STable)
    (hg:good L idx) (h:get k j idx=some a):(k,a)∈L:=by
  induction idx generalizing j with
  | empty=>simp [get] at h
  | leaf k' t=>
    by_cases hk:k=k'
    · subst k';have ht:t=a:=by simpa [get] using h
      simpa [good,ht] using hg
    · simp [get,hk] at h
  | node l r ihl ihr=>
    by_cases hj:j%2=0
    · exact ihl _ hg.1 (by simpa [get,hj] using h)
    · exact ihr _ hg.2 (by simpa [get,hj] using h)

end HuckelGramMemoTrie106
end

noncomputable section
open scoped BigOperators ComplexOrder
open Matrix HuckelGramLoss73 HuckelBipartiteDet61 HuckelMatrixEnergy59
namespace HuckelGramBridge73
variable {L R:Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def B (E:L→R→Prop) (θ:L→R→ℝ):Matrix L R ℂ:=fun i j=>if E i j then Complex.exp (Complex.I*θ i j) else 0
def degree (E:L→R→Prop) (i:R):ℝ:=((Finset.univ.filter (fun a:L=>E a i)).card:ℝ)
def z (A:R→R→Prop) (via:R→R→L) (θ:L→R→ℝ) (i j:R):ℂ:=if A i j then Complex.exp (Complex.I*(θ (via i j) j-θ (via i j) i)) else 1
lemma unit_pair (x y:ℝ):star (Complex.exp (Complex.I*x))*Complex.exp (Complex.I*y)=Complex.exp (Complex.I*(y-x)):=by
  rw [Complex.star_def,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem gram_eq (E:L→R→Prop) (A:R→R→Prop) (via:R→R→L)
    (hcommon:∀ i j:R,i≠j→∀ a:L,(E a i∧E a j)↔A i j∧a=via i j)
    (θ:L→R→ℝ): (B E θ)ᴴ*B E θ=HuckelGramLoss73.gram A (degree E) (z A via θ):=by
  classical
  ext i j
  by_cases hij:i=j
  · subst j
    simp only [HuckelGramLoss73.gram,if_pos rfl,Matrix.mul_apply,Matrix.conjTranspose_apply,B]
    have hd:(degree E i:ℂ)=∑ a:L,if E a i then 1 else 0:=by
      rw [←Finset.sum_filter]
      simp [degree]
    rw [hd]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h:E a i
    · simp only [if_pos h]
      change star (Complex.exp (Complex.I*(θ a i:ℂ)))*Complex.exp (Complex.I*(θ a i:ℂ))=1
      rw [unit_pair]
      simp
    · simp [h]
  · simp only [HuckelGramLoss73.gram,if_neg hij,Matrix.mul_apply,Matrix.conjTranspose_apply,B]
    by_cases hA:A i j
    · rw [if_pos hA,Finset.sum_eq_single (via i j)]
      · have he: E (via i j) i∧E (via i j) j:=(hcommon i j hij _).mpr ⟨hA,rfl⟩
        simp only [if_pos he.1,if_pos he.2,z,if_pos hA]
        exact unit_pair _ _
      · intro a ha hne
        have hn:¬(E a i∧E a j):=fun he=>hne ((hcommon i j hij a).mp he).2
        by_cases hi:E a i
        · have hj:¬E a j:=fun hj=>hn ⟨hi,hj⟩
          simp [hi,hj]
        · simp [hi]
      · simp
    · rw [if_neg hA]
      apply Finset.sum_eq_zero
      intro a ha
      have hn:¬(E a i∧E a j):=fun he=>hA ((hcommon i j hij a).mp he).1
      by_cases hi:E a i
      · have hj:¬E a j:=fun hj=>hn ⟨hi,hj⟩
        simp [hi,hj]
      · simp [hi]
def full (W:Matrix L R ℂ):Matrix (L⊕R) (L⊕R) ℂ:=Matrix.fromBlocks 0 W Wᴴ 0
lemma full_herm (W:Matrix L R ℂ):(full W).IsHermitian:=by
  unfold full Matrix.IsHermitian
  rw [Matrix.fromBlocks_conjTranspose]
  simp
lemma full_norm_eq (W:Matrix L R ℂ) (t:ℝ):
    ‖(1+((t:ℂ)*Complex.I)•full W).det‖=((1+((t:ℂ)*Complex.I)•full W).det).re:=by
  unfold full
  have h:=block_det_pos W t
  have hr:=Complex.pos_iff.mp h
  have he:((1+((t:ℂ)*Complex.I)•Matrix.fromBlocks 0 W Wᴴ 0).det)=((((1+((t:ℂ)*Complex.I)•Matrix.fromBlocks 0 W Wᴴ 0).det).re):ℂ):=by
    apply Complex.ext <;> simp [hr.2]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  simp
theorem energy_of_gram_loss (E:L→R→Prop) (A:R→R→Prop) (via:R→R→L)
    (hcommon:∀ i j:R,i≠j→∀ a:L,(E a i∧E a j)↔A i j∧a=via i j) (θ:L→R→ℝ)
    (hc:∀ k,0≤ lossCoeff A (degree E) (z A via θ) k):
    energy (full (B E θ))≤ energy (full (B E fun _ _=>0)):=by
  apply energy_le_of_det_shift _ _ (full_herm _) (full_herm _)
  intro t ht
  rw [full_norm_eq,full_norm_eq]
  unfold full
  rw [block_det_shift,block_det_shift,gram_eq E A via hcommon,gram_eq E A via hcommon]
  have hz:z A via (fun _ _=>0)=fun _ _=>1:=by funext i j;simp [z]
  rw [hz,←Complex.ofReal_pow]
  exact gram_coeff_implies_det A (degree E) (z A via θ) (t^2) (sq_nonneg _) hc
end HuckelGramBridge73
end

noncomputable section
open scoped BigOperators
open HuckelEdgePhase68 HuckelVectorCertificate68 HuckelGramBridge73
namespace HuckelGramPath73
variable {n a b:ℕ}
def singleVec (es:List (Fin n×Fin n)) (u v:Fin n):List ℤ:=
  es.map (fun e=>if e=(u,v) then 1 else if e=(v,u) then -1 else 0)
lemma singleVec_len (es:List (Fin n×Fin n)) (u v:Fin n):(singleVec es u v).length=es.length:=by simp [singleVec]
lemma singleVec_phase (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v) (es:List (Fin n×Fin n))
    (hn:es.Nodup) (ho:∀ e∈es,e.1<e.2) (u v:Fin n) (he:(u,v)∈es∨(v,u)∈es):
    vecPhase θ es (singleVec es u v)=Complex.exp (Complex.I*θ u v):=by
  unfold vecPhase singleVec
  let w:Fin n×Fin n→ℤ:=fun e=>if e=(u,v) then 1 else if e=(v,u) then -1 else 0
  change Complex.exp (Complex.I*(((es.zip (es.map w)).map (fun e=>(e.2:ℝ)*θ e.1.1 e.1.2)).sum:ℝ))=_
  have hzip:∀ l:List (Fin n×Fin n),l.zip (l.map w)=l.map (fun e=>(e,w e)):=by
    intro l;induction l <;> simp [*]
  rw [hzip,List.map_map,←List.sum_toFinset _ hn]
  congr 2
  rcases he with hf|hr
  · have huv:u<v:=ho _ hf
    have hrev:(v,u)∉es:=fun h=>lt_asymm huv (ho _ h)
    rw [Finset.sum_eq_single_of_mem (u,v) (List.mem_toFinset.mpr hf)]
    · simp [w,Function.comp_def]
    · intro e hm hne
      have hne':e≠(v,u):=fun h=>hrev (h ▸ List.mem_toFinset.mp hm)
      simp [w,Function.comp_def,hne,hne']
  · have hvu:v<u:=ho _ hr
    have hfor:(u,v)∉es:=fun h=>lt_asymm hvu (ho _ h)
    rw [Finset.sum_eq_single_of_mem (v,u) (List.mem_toFinset.mpr hr)]
    · have hn':(v,u)≠(u,v):=fun h=>ne_of_lt hvu (congrArg Prod.fst h)
      simp [w,Function.comp_def,hn',hs u v]
    · intro e hm hne
      have hne':e≠(u,v):=fun h=>hfor (h ▸ List.mem_toFinset.mp hm)
      simp [w,Function.comp_def,hne,hne']
def pathVec (es:List (Fin n×Fin n)) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) [DecidableRel A] (via:Fin b→Fin b→Fin a) (i j:Fin b):List ℤ:=
  if A j i then List.zipWith (·+·) (singleVec es (l (via j i)) (r i)) (singleVec es (r j) (l (via j i)))
  else List.replicate es.length 0
lemma pathVec_len (es:List (Fin n×Fin n)) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) [DecidableRel A] (via:Fin b→Fin b→Fin a) (i j:Fin b):
    (pathVec es l r A via i j).length=es.length:=by
  unfold pathVec
  split <;> simp [singleVec]
lemma pathVec_phase (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v) (es:List (Fin n×Fin n))
    (hn:es.Nodup) (ho:∀ e∈es,e.1<e.2) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) [DecidableRel A] (via:Fin b→Fin b→Fin a)
    (hvia:∀ i j,A j i→(((l (via j i),r i)∈es∨(r i,l (via j i))∈es)∧((r j,l (via j i))∈es∨(l (via j i),r j)∈es)))
    (i j:Fin b):
    z A via (fun x y=>θ (l x) (r y)) j i=vecPhase θ es (pathVec es l r A via i j):=by
  unfold z pathVec
  split_ifs with h
  · obtain ⟨h1,h2⟩:=hvia i j h
    rw [phase_add θ es _ _ (singleVec_len _ _ _) (singleVec_len _ _ _),singleVec_phase θ hs es hn ho _ _ h1,singleVec_phase θ hs es hn ho _ _ h2,←Complex.exp_add]
    congr 1
    rw [hs (l (via j i)) (r j)]
    push_cast
    ring
  · change 1=Complex.exp (Complex.I*vecAngle θ es (List.replicate es.length 0))
    simp [HuckelGramVector73.zeroAngle]
lemma diag_z (θ:Fin n→Fin n→ℝ) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) (via:Fin b→Fin b→Fin a) (i:Fin b):
    z A via (fun x y=>θ (l x) (r y)) i i=1:=by
  unfold z
  split <;> simp
end HuckelGramPath73
end

noncomputable section
open scoped BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open HuckelGramPath73 HuckelEdgePhase68 HuckelVectorCertificate68 HuckelGramBridge73
namespace HuckelGramGauge77
variable {n a b:ℕ}
abbrev V:=ℤ×ℤ×Bool
def Potential (θ:Fin n→Fin n→ℝ) (paths:Fin n→List (Fin n×Fin n)) (i:Fin n):ℝ:=
  ((paths i).map (fun e=>θ e.1 e.2)).sum
def gauge (θ:Fin n→Fin n→ℝ) (paths:Fin n→List (Fin n×Fin n)) (i j:Fin n):ℝ:=
  θ i j+Potential θ paths i-Potential θ paths j
def treeEdge (paths:Fin n→List (Fin n×Fin n)) (u v:Fin n):Prop:=
  paths v=paths u++[(u,v)]∨paths u=paths v++[(v,u)]
instance (paths:Fin n→List (Fin n×Fin n)) (u v:Fin n):Decidable (treeEdge paths u v):=by unfold treeEdge;infer_instance
lemma gauge_skew (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (paths:Fin n→List (Fin n×Fin n)):∀ u v,gauge θ paths v u= -gauge θ paths u v:=by
  intro u v
  unfold gauge
  rw [hs u v]
  ring
lemma gauge_tree_zero (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (paths:Fin n→List (Fin n×Fin n)) (u v:Fin n) (h:treeEdge paths u v):
    gauge θ paths u v=0:=by
  rcases h with h|h
  · unfold gauge Potential
    rw [h,List.map_append,List.sum_append]
    simp <;> ring
  · unfold gauge Potential
    rw [h,List.map_append,List.sum_append]
    simp [hs u v]
def ambientPotential (sites:Fin n→V) (paths:Fin n→List (Fin n×Fin n)) (θ:V→V→ℝ) (v:V):ℝ:=
  ∑ i:Fin n,if sites i=v then Potential (fun x y=>θ (sites x) (sites y)) paths i else 0
lemma ambient_at (sites:Fin n→V) (hs:Function.Injective sites) (paths:Fin n→List (Fin n×Fin n))
    (θ:V→V→ℝ) (i:Fin n):ambientPotential sites paths θ (sites i)=
      Potential (fun x y=>θ (sites x) (sites y)) paths i:=by
  classical
  simp [ambientPotential,hs.eq_iff]
def ambientGauge (sites:Fin n→V) (paths:Fin n→List (Fin n×Fin n)) (θ:V→V→ℝ) (u v:V):ℝ:=
  θ u v + ambientPotential sites paths θ u - ambientPotential sites paths θ v
lemma ambient_gauge_sites (sites:Fin n→V) (hs:Function.Injective sites) (paths:Fin n→List (Fin n×Fin n))
    (θ:V→V→ℝ) (i j:Fin n):ambientGauge sites paths θ (sites i) (sites j)=
      gauge (fun x y=>θ (sites x) (sites y)) paths i j:=by
  simp [ambientGauge,gauge,ambient_at sites hs]
lemma ambient_gauge_skew (sites:Fin n→V) (paths:Fin n→List (Fin n×Fin n)) (θ:V→V→ℝ)
    (hs:∀ u v,θ v u= -θ u v):∀ u v,ambientGauge sites paths θ v u= -ambientGauge sites paths θ u v:=by
  intro u v
  unfold ambientGauge
  rw [hs u v]
  ring
lemma ambient_energy (H:Finset (ℤ×ℤ)) (sites:Fin n→V) (paths:Fin n→List (Fin n×Fin n)) (θ:V→V→ℝ):
    traceAbs (hamiltonian H (ambientGauge sites paths θ))=traceAbs (hamiltonian H θ):=
  traceAbs_gauge H θ (ambientPotential sites paths θ)
lemma singleVec_absent (es:List (Fin n×Fin n)) (u v:Fin n) (hf:(u,v)∉es) (hr:(v,u)∉es):
    singleVec es u v=List.replicate es.length 0:=by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    have he1:e≠(u,v):=fun h=>hf (by simp [h])
    have he2:e≠(v,u):=fun h=>hr (by simp [h])
    have ht1:(u,v)∉es:=fun h=>hf (by simp [h])
    have ht2:(v,u)∉es:=fun h=>hr (by simp [h])
    have hi:=ih ht1 ht2
    unfold singleVec at hi
    simp [singleVec,he1,he2,List.replicate_succ,hi]
lemma singleVec_phase_zero (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v) (es:List (Fin n×Fin n))
    (hn:es.Nodup) (ho:∀ e∈es,e.1<e.2) (u v:Fin n)
    (he:(u,v)∈es∨(v,u)∈es∨θ u v=0):
    vecPhase θ es (singleVec es u v)=Complex.exp (Complex.I*θ u v):=by
  by_cases hf:(u,v)∈es
  · exact singleVec_phase θ hs es hn ho u v (Or.inl hf)
  · by_cases hr:(v,u)∈es
    · exact singleVec_phase θ hs es hn ho u v (Or.inr hr)
    · have hz:θ u v=0:=(he.resolve_left hf).resolve_left hr
      rw [singleVec_absent es u v hf hr]
      change Complex.exp (Complex.I*vecAngle θ es (List.replicate es.length 0))=_
      simp [HuckelGramVector73.zeroAngle,hz]
lemma pathVec_phase_zero (θ:Fin n→Fin n→ℝ) (hs:∀ u v,θ v u= -θ u v)
    (es:List (Fin n×Fin n)) (hn:es.Nodup) (ho:∀ e∈es,e.1<e.2) (l:Fin a→Fin n) (r:Fin b→Fin n)
    (A:Fin b→Fin b→Prop) [DecidableRel A] (via:Fin b→Fin b→Fin a)
    (hvia:∀ i j,A j i→(((l (via j i),r i)∈es∨(r i,l (via j i))∈es∨θ (l (via j i)) (r i)=0)∧
      ((r j,l (via j i))∈es∨(l (via j i),r j)∈es∨θ (r j) (l (via j i))=0)))
    (i j:Fin b):z A via (fun x y=>θ (l x) (r y)) j i=vecPhase θ es (pathVec es l r A via i j):=by
  unfold z pathVec
  split_ifs with h
  · obtain ⟨h1,h2⟩:=hvia i j h
    rw [phase_add θ es _ _ (singleVec_len _ _ _) (singleVec_len _ _ _),
      singleVec_phase_zero θ hs es hn ho _ _ h1,singleVec_phase_zero θ hs es hn ho _ _ h2,←Complex.exp_add]
    congr 1
    rw [hs (l (via j i)) (r j)]
    push_cast
    ring
  · change 1=Complex.exp (Complex.I*vecAngle θ es (List.replicate es.length 0))
    simp [HuckelGramVector73.zeroAngle]
end HuckelGramGauge77
end

noncomputable section
open HuckelGramAllRows73 HuckelAssignmentTable68 HuckelGramLoss73
open HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyAgg77 HuckelGramPolyBound78
open HuckelGramPolyFast78 HuckelGramEnum74 HuckelAssignmentEnum68 HuckelGramPolyPacked77 HuckelGramPolyBase77
open HuckelGramPacked74 HuckelGramFixed73 HuckelCoefficientTable68 HuckelAssignmentCert68 HuckelEdgePhase68 HuckelThreeHex60
namespace HuckelGramMemoCert105
variable {r n:ℕ}
def decodeEnc (rad len:ℕ) (t:NTable):PTable:=
  t.map (fun p=>(p.1,HuckelWidePack74.unpack rad len ((p.2+(HuckelWidePack74.offset rad len:ℤ)).toNat)))
lemma decode_enc (rad len:ℕ) (t:PTable) (hl:allLen len t) (hb:bounded rad t):
    decodeEnc rad len (encTable (HuckelWidePack74.base rad:ℤ) t)=t:=by
  unfold decodeEnc encTable
  rw [List.map_map]
  have hh:∀ p∈t,((fun q:ℕ×ℤ=> (q.1,HuckelWidePack74.unpack rad len ((q.2+(HuckelWidePack74.offset rad len:ℤ)).toNat))) ∘
      (fun p:ℕ×Poly=>(p.1,enc (HuckelWidePack74.base rad:ℤ) p.2))) p=p:=by
    intro p hp
    simp only [Function.comp_apply,Prod.mk.eta]
    congr 1
    have hlen:=hl p hp
    rw [←hlen,enc_eq,←HuckelWidePack74.signed_offset_pack rad p.2 (hb p hp),Int.toNat_natCast]
    exact HuckelWidePack74.unpack_pack rad p.2 (hb p hp)
  exact (List.map_congr_left hh).trans (List.map_id t)
theorem table_perm (rad len:ℕ) (a b:PTable) (ha:allLen len a) (hb:allLen len b)
    (hba:bounded rad a) (hbb:bounded rad b)
    (he:(encTable (HuckelWidePack74.base rad:ℤ) a).Perm (encTable (HuckelWidePack74.base rad:ℤ) b)):a.Perm b:=by
  have hp:=he.map (fun p:ℕ×ℤ=>(p.1,HuckelWidePack74.unpack rad len ((p.2+(HuckelWidePack74.offset rad len:ℤ)).toNat)))
  change (decodeEnc rad len (encTable (HuckelWidePack74.base rad:ℤ) a)).Perm (decodeEnc rad len (encTable (HuckelWidePack74.base rad:ℤ) b)) at hp
  rwa [decode_enc rad len a ha hba,decode_enc rad len b hb hbb] at hp
theorem certified_perm (d:Fin r→ℕ) (code:Fin r→Fin r→ℤ) (rs:List (Row (Fin r)×ℕ)) (req:ℕ)
    (B D:ℕ) (hd:∀ i,d i≤ D) (hr:rs.length=r) (hb:∀ p∈rs,p.1.2.length≤ B)
    (expected:PTable) (heLen:allLen (r+1) expected)
    (heBound:bounded (B^r*(1+D)^r) expected)
    (he:(scalarFast (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) d code rs req).Perm
      (encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) expected)):
    (fast d code rs req).Perm expected:=by
  have hfast:fast d code rs req=polyAgg (rowsPre d code rs req):=rfl
  have haLen:allLen (r+1) (fast d code rs req):=by
    rw [hfast]
    exact allLen_polyAgg _ _ (pre_len d code rs req D hd hr)
  have haBound:bounded (B^r*(1+D)^r) (fast d code rs req):=by
    rw [hfast]
    intro p hp x hx
    have h1:=abs_le_mass x p.2 hx
    have h2:=mass_le_total p _ hp
    have h3:=total_polyAgg (rowsPre d code rs req)
    have h4:=pre_mass d code rs req B D hd hr hb
    omega
  have haEnc:(encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) (fast d code rs req)).Perm
      (encTable (HuckelWidePack74.base (B^r*(1+D)^r):ℤ) expected):=by
    rw [enc_fast]
    exact he
  exact table_perm (B^r*(1+D)^r) (r+1) _ _ haLen heLen haBound heBound haEnc

end HuckelGramMemoCert105
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators
open Matrix HuckelGramBridge73 HuckelMatrixEnergy59
namespace HuckelGramGroundBridge73
abbrev V:=ℤ×ℤ×Bool
abbrev Cell:=ℤ×ℤ
variable {a b:ℕ}
def vertexEquiv (H:Finset Cell) (f:Fin a⊕Fin b→V) (hi:Function.Injective f)
    (hs:Finset.univ.image f=verts H):(Fin a⊕Fin b)≃verts H:=
  Equiv.ofBijective (fun i=>⟨f i,by rw [←hs];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun i j h=>hi (congrArg Subtype.val h),fun v=>by
      have hm:v.val∈Finset.univ.image f:=by rw [hs];exact v.property
      obtain ⟨i,_,he⟩:=Finset.mem_image.mp hm
      exact ⟨i,Subtype.ext he⟩⟩
lemma star_exp (x:ℝ):star (Complex.exp (Complex.I*x))=Complex.exp (Complex.I*(-x:ℝ)):=by
  rw [Complex.star_def,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring
theorem block_eq (H:Finset Cell) (l:Fin a→V) (r:Fin b→V)
    (hsites:Finset.univ.image (Sum.elim l r)=verts H)
    (hinj:Function.Injective (Sum.elim l r))
    (E:Fin a→Fin b→Prop)
    (hLL:∀ i j,¬IsEdge H (l i) (l j)) (hRR:∀ i j,¬IsEdge H (r i) (r j))
    (hLR:∀ i j,IsEdge H (l i) (r j)↔E i j)
    (hRL:∀ i j,IsEdge H (r j) (l i)↔E i j)
    (θ:V→V→ℝ) (hs:∀ u v,θ v u= -θ u v):
    (hamiltonian H θ).submatrix (vertexEquiv H (Sum.elim l r) hinj hsites) (vertexEquiv H (Sum.elim l r) hinj hsites)=
      full (B E (fun i j=>θ (l i) (r j))):=by
  classical
  ext i j
  cases i with
  | inl i=>cases j with
    | inl j=>
      change (if IsEdge H (l i) (l j) then Complex.exp (Complex.I*(θ (l i) (l j):ℂ)) else 0)=0
      rw [if_neg (hLL i j)]
    | inr j=>
      change (if IsEdge H (l i) (r j) then Complex.exp (Complex.I*(θ (l i) (r j):ℂ)) else 0)=
        (if E i j then Complex.exp (Complex.I*(θ (l i) (r j):ℂ)) else 0)
      rw [hLR]
  | inr i=>cases j with
    | inl j=>
      change (if IsEdge H (r i) (l j) then Complex.exp (Complex.I*(θ (r i) (l j):ℂ)) else 0)=
        star (if E j i then Complex.exp (Complex.I*(θ (l j) (r i):ℂ)) else 0)
      rw [hRL]
      by_cases h:E j i
      · rw [if_pos h,if_pos h,star_exp,hs (l j) (r i)]
      · simp [h]
    | inr j=>
      change (if IsEdge H (r i) (r j) then Complex.exp (Complex.I*(θ (r i) (r j):ℂ)) else 0)=0
      rw [if_neg (hRR i j)]
theorem energy_eq_block (H:Finset Cell) (l:Fin a→V) (r:Fin b→V)
    (hsites:Finset.univ.image (Sum.elim l r)=verts H) (hinj:Function.Injective (Sum.elim l r))
    (E:Fin a→Fin b→Prop) (hLL:∀ i j,¬IsEdge H (l i) (l j)) (hRR:∀ i j,¬IsEdge H (r i) (r j))
    (hLR:∀ i j,IsEdge H (l i) (r j)↔E i j) (hRL:∀ i j,IsEdge H (r j) (l i)↔E i j)
    (θ:V→V→ℝ) (hs:∀ u v,θ v u= -θ u v):
    traceAbs (hamiltonian H θ)=energy (full (B E (fun i j=>θ (l i) (r j)))):=by
  classical
  let e:=vertexEquiv H (Sum.elim l r) hinj hsites
  have he:=block_eq H l r hsites hinj E hLL hRR hLR hRL θ hs
  change (hamiltonian H θ).submatrix e e=_ at he
  rw [←he]
  unfold traceAbs energy
  have h:=Matrix.charpoly_reindex e.symm (hamiltonian H θ)
  change ((hamiltonian H θ).submatrix e e).charpoly=(hamiltonian H θ).charpoly at h
  rw [h]
end HuckelGramGroundBridge73
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391768
-- Retain lattice maps, adjacency and connected growth; replace the six-cell census.
noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelLattice59
namespace HuckelPureTriadGeo74
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
def cellIso (a b:ℤ) (s:Bool):Cell≃Cell where
  toFun c:=if s then (c.1+a,c.2+b) else (a+1-c.1,b+1-c.2)
  invFun c:=if s then (c.1-a,c.2-b) else (a+1-c.1,b+1-c.2)
  left_inv c:=by rcases c with ⟨x,y⟩;cases s <;> simp [Prod.ext_iff] <;> omega
  right_inv c:=by rcases c with ⟨x,y⟩;cases s <;> simp [Prod.ext_iff] <;> omega
def vertexIso (a b:ℤ) (s:Bool):V≃V where
  toFun v:=if s then (v.1+a,v.2.1+b,v.2.2) else (a-v.1,b-v.2.1,!v.2.2)
  invFun v:=if s then (v.1-a,v.2.1-b,v.2.2) else (a-v.1,b-v.2.1,!v.2.2)
  left_inv v:=by rcases v with ⟨x,y,t⟩;cases s <;> cases t <;> simp [Prod.ext_iff] <;> omega
  right_inv v:=by rcases v with ⟨x,y,t⟩;cases s <;> cases t <;> simp [Prod.ext_iff] <;> omega
lemma cells_map (a b:ℤ) (s:Bool) (v:V):
    cellsOf (vertexIso a b s v)=(cellsOf v).map (cellIso a b s).toEmbedding:=by
  rcases v with ⟨x,y,t⟩
  ext c
  rcases c with ⟨u,w⟩
  cases s <;> cases t <;> simp [cellsOf,vertexIso,cellIso,Finset.mem_map,Prod.ext_iff] <;> omega
def mapH (a b:ℤ) (s:Bool) (H:Finset Cell):Finset Cell:=
  H.map (cellIso a b s).toEmbedding
def H0:Finset Cell:={(0,0),(0,1),(1,0)}
lemma H0_map (a b:ℤ) (s:Bool):mapH a b s H0=cellsOf (a,b,s):=by
  ext c
  rcases c with ⟨u,v⟩
  cases s <;> simp [mapH,H0,cellsOf,cellIso,Finset.mem_map,Prod.ext_iff] <;> omega
end HuckelPureTriadGeo74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
namespace HuckelPureFaceAdj74
abbrev Cell:=ℤ×ℤ
lemma cell_adj_symm (c d:Cell):cellAdj c d↔cellAdj d c:=by
  rcases c with ⟨a,b⟩
  rcases d with ⟨x,y⟩
  simp [cellAdj,Prod.ext_iff]
  omega
lemma cell_graph_rel (c d:Cell):cellGraph.Adj c d↔cellAdj c d:=by
  unfold cellGraph SimpleGraph.fromRel
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · exact (cell_adj_symm d c).mp h
  · intro h
    refine ⟨?_,Or.inl h⟩
    intro he
    subst d
    rcases c with ⟨a,b⟩
    simp [cellAdj,Prod.ext_iff] at h
def neighbors (a b:ℤ):Finset Cell :=
  {(a+1,b),(a,b+1),(a-1,b+1),(a-1,b),(a,b-1),(a+1,b-1)}
lemma mem_neighbors (a b:ℤ) (c:Cell):c∈neighbors a b↔cellAdj (a,b) c:=by
  rcases c with ⟨x,y⟩
  simp [neighbors,cellAdj,Prod.ext_iff]
  omega
end HuckelPureFaceAdj74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelLattice59
namespace HuckelPureIso74
set_option maxHeartbeats 1200000 in
abbrev Cell:=ℤ×ℤ
set_option maxHeartbeats 1200000 in
abbrev V:=ℤ×ℤ×Bool
set_option maxHeartbeats 1200000 in
structure Iso where
  cell : Cell ≃ Cell
  vertex : V ≃ V
  cells_map : ∀ v, cellsOf (vertex v)=(cellsOf v).map cell.toEmbedding
set_option maxHeartbeats 1200000 in
def mapH (e:Iso) (H:Finset Cell):Finset Cell:=H.map e.cell.toEmbedding
set_option maxHeartbeats 1200000 in
lemma verts_mem_map (e:Iso) (H:Finset Cell) (v:V):
    e.vertex v∈verts (mapH e H)↔v∈verts H:=by
  rw [vertex_membership,vertex_membership,e.cells_map]
  unfold mapH
  constructor
  · rintro ⟨c,hc,hcv⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hc
    obtain ⟨w,hw,he⟩:=Finset.mem_map.mp hcv
    exact ⟨d,hd,e.cell.injective he ▸ hw⟩
  · rintro ⟨c,hc,hcv⟩
    exact ⟨e.cell c,Finset.mem_map.mpr ⟨c,hc,rfl⟩,Finset.mem_map.mpr ⟨c,hcv,rfl⟩⟩
set_option maxHeartbeats 1200000 in
def vertsIso (e:Iso) (H:Finset Cell):verts H≃verts (mapH e H) where
  toFun v:=⟨e.vertex v.val,(verts_mem_map e H v.val).mpr v.property⟩
  invFun v:=⟨e.vertex.symm v.val,(verts_mem_map e H _).mp (by simpa using v.property)⟩
  left_inv v:=Subtype.ext (by simp)
  right_inv v:=Subtype.ext (by simp)
set_option maxHeartbeats 1200000 in
lemma edges_map (e:Iso) (H:Finset Cell) (u v:V):
    IsEdge (mapH e H) (e.vertex u) (e.vertex v)↔IsEdge H u v:=by
  unfold IsEdge
  rw [ne_eq,e.vertex.injective.eq_iff,e.cells_map,e.cells_map,←Finset.map_inter,Finset.card_map]
  unfold mapH
  constructor
  · rintro ⟨hne,hcard,c,hc,hcH⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hc
    obtain ⟨w,hw,he⟩:=Finset.mem_map.mp hcH
    exact ⟨hne,hcard,d,hd,e.cell.injective he ▸ hw⟩
  · rintro ⟨hne,hcard,c,hc,hcH⟩
    exact ⟨hne,hcard,e.cell c,Finset.mem_map.mpr ⟨c,hc,rfl⟩,Finset.mem_map.mpr ⟨c,hcH,rfl⟩⟩
set_option maxHeartbeats 1200000 in
theorem energy_map (e:Iso) (H:Finset Cell) (θ:V→V→ℝ):
    traceAbs (hamiltonian (mapH e H) θ)=
      traceAbs (hamiltonian H (fun u v=>θ (e.vertex u) (e.vertex v))):=by
  classical
  have he:(hamiltonian (mapH e H) θ).submatrix (vertsIso e H) (vertsIso e H)=
      hamiltonian H (fun u v=>θ (e.vertex u) (e.vertex v)):=by
    ext u v
    simp only [hamiltonian,Matrix.submatrix_apply,vertsIso,Equiv.coe_fn_mk]
    rw [if_congr (edges_map e H u v) rfl rfl]
  unfold traceAbs
  rw [←he]
  have h:=Matrix.charpoly_reindex (vertsIso e H).symm (hamiltonian (mapH e H) θ)
  change ((hamiltonian (mapH e H) θ).submatrix (vertsIso e H) (vertsIso e H)).charpoly=(hamiltonian (mapH e H) θ).charpoly at h
  rw [h]
set_option maxHeartbeats 1200000 in
def ZeroFlux (H:Finset Cell):Prop :=
  ∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0)
set_option maxHeartbeats 1200000 in
theorem zeroFlux_map (e:Iso) (H:Finset Cell) (h:ZeroFlux H):ZeroFlux (mapH e H):=by
  intro θ hs
  rw [energy_map,energy_map]
  exact h _ (fun u v=>hs _ _)
set_option maxHeartbeats 1200000 in
def reflCell : Cell≃Cell where
  toFun c:=(c.2,c.1)
  invFun c:=(c.2,c.1)
  left_inv c:=by rcases c with ⟨a,b⟩;rfl
  right_inv c:=by rcases c with ⟨a,b⟩;rfl
set_option maxHeartbeats 1200000 in
def reflVertex : V≃V where
  toFun v:=(v.2.1,v.1,v.2.2)
  invFun v:=(v.2.1,v.1,v.2.2)
  left_inv v:=by rcases v with ⟨a,b,s⟩;rfl
  right_inv v:=by rcases v with ⟨a,b,s⟩;rfl
set_option maxHeartbeats 1200000 in
def reflection : Iso where
  cell:=reflCell
  vertex:=reflVertex
  cells_map v:=by
    rcases v with ⟨a,b,s⟩
    ext c;rcases c with ⟨x,y⟩
    cases s <;> simp [cellsOf,reflCell,reflVertex,Finset.mem_map,Prod.ext_iff] <;> omega
set_option maxHeartbeats 1200000 in
def rotCell : Cell≃Cell where
  toFun c:=(1-c.1-c.2,c.1)
  invFun c:=(c.2,1-c.1-c.2)
  left_inv c:=by rcases c with ⟨a,b⟩;simp [Prod.ext_iff] <;> omega
  right_inv c:=by rcases c with ⟨a,b⟩;simp [Prod.ext_iff] <;> omega
set_option maxHeartbeats 1200000 in
def rotVertex : V≃V where
  toFun v:=(-v.1-v.2.1-(if v.2.2 then 0 else 1),v.1,v.2.2)
  invFun v:=(v.2.1,-v.1-v.2.1-(if v.2.2 then 0 else 1),v.2.2)
  left_inv v:=by rcases v with ⟨a,b,s⟩;cases s <;> simp [Prod.ext_iff] <;> omega
  right_inv v:=by rcases v with ⟨a,b,s⟩;cases s <;> simp [Prod.ext_iff] <;> omega
set_option maxHeartbeats 1200000 in
def rotation : Iso where
  cell:=rotCell
  vertex:=rotVertex
  cells_map v:=by
    rcases v with ⟨a,b,s⟩
    ext c;rcases c with ⟨x,y⟩
    cases s <;> simp [cellsOf,rotCell,rotVertex,Finset.mem_map,Prod.ext_iff] <;> omega
set_option maxHeartbeats 1200000 in
def translate (a b:ℤ) (s:Bool):Iso where
  cell:=HuckelPureTriadGeo74.cellIso a b s
  vertex:=HuckelPureTriadGeo74.vertexIso a b s
  cells_map:=HuckelPureTriadGeo74.cells_map a b s
set_option maxHeartbeats 1200000 in
def H0:Finset Cell:=HuckelPureTriadGeo74.H0
set_option maxHeartbeats 1200000 in
def HB:Finset Cell:=insert (1,1) H0
set_option maxHeartbeats 1200000 in
lemma rot_H0:mapH rotation H0=H0:=by decide
end HuckelPureIso74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelLattice59 HuckelPureFaceAdj74
namespace HuckelPureFourClass74
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
lemma translate_adj (a b:ℤ) (s:Bool) (u v:Cell):
    cellAdj ((translate a b s).cell u) ((translate a b s).cell v)↔cellAdj u v:=by
  rcases u with ⟨x,y⟩;rcases v with ⟨z,w⟩
  cases s <;> simp [HuckelPureIso74.translate,HuckelPureTriadGeo74.cellIso,cellAdj,Prod.ext_iff] <;> omega
lemma translate_H0 (a b:ℤ) (s:Bool):mapH (translate a b s) H0=cellsOf (a,b,s):=
  HuckelPureTriadGeo74.H0_map a b s
end HuckelPureFourClass74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelLattice59 HuckelPureFaceAdj74 HuckelPureIso74
namespace HuckelPureFiveStructure74
abbrev Cell:=ℤ×ℤ
lemma crossing (H T:Finset Cell) (hsub:T⊆H) (hne:T.Nonempty) (hproper:¬H⊆T)
    (hc:(cellGraph.induce (↑H:Set Cell)).Connected):
    ∃ c∈H, c∉T∧∃ d∈T,cellAdj d c:=by
  classical
  obtain ⟨d,hd⟩:=hne
  obtain ⟨c,hcH,hcT⟩:=Finset.not_subset.mp hproper
  let D:(↑H:Set Cell):=⟨d,hsub hd⟩
  let C:(↑H:Set Cell):=⟨c,hcH⟩
  by_contra! h
  obtain ⟨w⟩:=hc.preconnected D C
  have step (u v:(↑H:Set Cell)) (he:(cellGraph.induce (↑H:Set Cell)).Adj u v) (hu:u.val∈T):v.val∈T:=by
    by_contra hn
    exact h v.val v.property hn u.val hu ((cell_graph_rel _ _).mp he)
  have all {u v:(↑H:Set Cell)} (p:(cellGraph.induce (↑H:Set Cell)).Walk u v) (hu:u.val∈T):v.val∈T:=by
    induction p with
    | nil=>exact hu
    | cons ha p ih=>exact ih (step _ _ ha hu)
  exact hcT (all w hd)
end HuckelPureFiveStructure74
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureFourClass74 HuckelLattice59 HuckelPureFiveStructure74
namespace HuckelPureFiveClass74
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
def near (H:Finset Cell):Finset Cell:=
  (H.biUnion (fun p=>HuckelPureFaceAdj74.neighbors p.1 p.2)) \ H
lemma mem_near (H:Finset Cell) (c:Cell):
    c∈near H↔(∃ d∈H,cellAdj d c)∧c∉H:=by
  simp [near,HuckelPureFaceAdj74.mem_neighbors]
def rotateN : Fin 3→Finset Cell→Finset Cell
  | 0,H=>H
  | 1,H=>mapH rotation H
  | 2,H=>mapH rotation (mapH rotation H)
end HuckelPureFiveClass74
end

section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureFourClass74 HuckelPureFiveClass74
namespace HuckelPureIsoCompose105
abbrev Cell:=ℤ×ℤ
abbrev V:=ℤ×ℤ×Bool
def identity:Iso where
  cell:=Equiv.refl Cell
  vertex:=Equiv.refl V
  cells_map v:=by simp
def compose (f g:Iso):Iso where
  cell:=f.cell.trans g.cell
  vertex:=f.vertex.trans g.vertex
  cells_map v:=by
    change cellsOf (g.vertex (f.vertex v))=(cellsOf v).map (f.cell.trans g.cell).toEmbedding
    rw [g.cells_map,f.cells_map,Finset.map_map]
    congr 1
lemma map_identity (H:Finset Cell):mapH identity H=H:=by simp [mapH,identity]
lemma map_compose (f g:Iso) (H:Finset Cell):mapH (compose f g) H=mapH g (mapH f H):=by
  unfold mapH
  rw [Finset.map_map]
  congr 1
lemma map_insert (f:Iso) (c:Cell) (H:Finset Cell):mapH f (insert c H)=insert (f.cell c) (mapH f H):=by
  unfold mapH
  rw [Finset.map_insert]
  rfl
def AdjPres (f:Iso):Prop:=∀ u v:Cell,cellAdj (f.cell u) (f.cell v)↔cellAdj u v
lemma identity_adj:AdjPres identity:=by intro u v;rfl
lemma compose_adj (f g:Iso) (hf:AdjPres f) (hg:AdjPres g):AdjPres (compose f g):=by
  intro u v
  change cellAdj (g.cell (f.cell u)) (g.cell (f.cell v))↔_
  rw [hg,hf]
lemma reflection_adj:AdjPres reflection:=by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [reflection,reflCell,cellAdj,Prod.ext_iff] <;> omega
lemma rotation_adj:AdjPres rotation:=by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [HuckelPureIso74.rotation,rotCell,cellAdj,Prod.ext_iff] <;> omega
lemma translated_adj (a b:ℤ) (s:Bool):AdjPres (translate a b s):=translate_adj a b s
def rotateIso : Fin 3→Iso
  | 0=>identity
  | 1=>rotation
  | 2=>compose rotation rotation
lemma rotateIso_adj (r:Fin 3):AdjPres (rotateIso r):=by
  fin_cases r
  · exact identity_adj
  · exact rotation_adj
  · exact compose_adj _ _ rotation_adj rotation_adj
end HuckelPureIsoCompose105
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureIsoCompose105
open HuckelLattice59 (same_orientation_inter_le_one)
open HuckelPureFourClass74 (translate_H0)
open HuckelPureFiveClass74 (near mem_near)
open HuckelPureFiveStructure74 (crossing)
namespace SevenCell
abbrev C := ℤ × ℤ
abbrev V := ℤ × ℤ × Bool

/-- Two opposite interior sites with two common cells force a four-cell rhombus.
Rotating about the first site fixes its three cells and changes the fourth. -/
def ContainsShape (H S : Finset C) : Prop :=
  ∃ f : Iso, AdjPres f ∧ mapH f S ⊆ H

set_option maxHeartbeats 1500000 in
lemma fromOpposite (H : Finset C) (a b x y : ℤ)
    (hu : cellsOf (a,b,true) ⊆ H) (hv : cellsOf (x,y,false) ⊆ H)
    (h : 2 ≤ (cellsOf (a,b,true) ∩ cellsOf (x,y,false)).card) : ContainsShape H HB := by
  have ht : (x=a ∧ y=b) ∨ (x=a-1 ∧ y=b) ∨ (x=a ∧ y=b-1) := by
    obtain ⟨⟨p,q⟩,⟨r,s⟩,hp,hr,hne⟩ := Finset.one_lt_card_iff.mp h
    simp only [cellsOf, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hp hr hne
    grind
  rcases ht with (⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩) <;> subst x y
  · refine ⟨translate a b true, translated_adj _ _ _, ?_⟩
    rw [HB, map_insert, translate_H0]
    refine Finset.insert_subset_iff.mpr ⟨hv ?_,hu⟩
    simp [HuckelPureIso74.translate, HuckelPureTriadGeo74.cellIso, cellsOf, add_comm]
  · refine ⟨compose rotation (translate a b true),
      compose_adj _ _ rotation_adj (translated_adj _ _ _), ?_⟩
    rw [map_compose, show mapH rotation HB = insert (-1,1) H0 by decide,
        map_insert, translate_H0]
    refine Finset.insert_subset_iff.mpr ⟨hv ?_,hu⟩
    simp [HuckelPureIso74.translate, HuckelPureTriadGeo74.cellIso, cellsOf, Prod.ext_iff] <;> omega
  · refine ⟨compose (compose rotation rotation) (translate a b true),
      compose_adj _ _ (compose_adj _ _ rotation_adj rotation_adj) (translated_adj _ _ _), ?_⟩
    rw [map_compose, show mapH (compose rotation rotation) HB = insert (1,-1) H0 by decide,
        map_insert, translate_H0]
    refine Finset.insert_subset_iff.mpr ⟨hv ?_,hu⟩
    simp [HuckelPureIso74.translate, HuckelPureTriadGeo74.cellIso, cellsOf, Prod.ext_iff] <;> omega

def HasSharedPair (H : Finset C) : Prop :=
  ∃ u v : V, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧ 2 ≤ (cellsOf u ∩ cellsOf v).card

lemma rhombus (H : Finset C) (h : HasSharedPair H) : ContainsShape H HB := by
  obtain ⟨⟨a,b,p⟩,⟨x,y,q⟩,hu,hv,hne,ht⟩ := h
  have hpq : p ≠ q := by
    intro e
    have := same_orientation_inter_le_one _ _ hne e
    omega
  cases p <;> cases q
  · exact False.elim (hpq rfl)
  · rw [Finset.inter_comm] at ht
    exact fromOpposite H x y a b hv hu ht
  · exact fromOpposite H a b x y hu hv ht
  · exact False.elim (hpq rfl)

lemma extendOnce (H S : Finset C) (hb : IsBenzenoid H) (f : Iso) (ha : AdjPres f)
    (hs : mapH f S ⊆ H) (hn : 0 < S.card) (ht : S.card < H.card) :
    ∃ c ∈ near S, mapH f (insert c S) ⊆ H := by
  have he : (mapH f S).card = S.card := Finset.card_map _
  obtain ⟨y,hy,hout,d,hd,had⟩ := crossing H (mapH f S) hs
    (Finset.card_pos.mp (by omega)) (by intro h; have := Finset.card_le_card h; omega) hb.2.1
  obtain ⟨x,rfl⟩ := f.cell.surjective y
  obtain ⟨z,hz,heq⟩ := Finset.mem_map.mp hd
  change f.cell z = d at heq
  subst d
  refine ⟨x,(mem_near _ _).mpr ⟨⟨z,hz,(ha _ _).mp had⟩,?_⟩,?_⟩
  · intro hx
    exact hout (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
  · rw [map_insert]
    exact Finset.insert_subset_iff.mpr ⟨hy,hs⟩

end SevenCell
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureIsoCompose105
open HuckelPureFiveClass74 (near mem_near)
namespace SevenCell

/-- An entry records the added cell, the resulting shape and the symmetry
carrying that representative back to the extension. -/
abbrev Entry (m : ℕ) := C × Fin m × Fin 3 × Bool × ℤ × ℤ × Bool

variable {m : ℕ}

def symOf (w : Entry m) : Iso :=
  let (_,_,r,f,a,b,s) := w
  compose (compose (rotateIso r) (if f then reflection else identity))
    (HuckelPureIso74.translate a b s)

lemma symOf_preserves (w : Entry m) : AdjPres (symOf w) := by
  rcases w with ⟨c,j,r,f,a,b,s⟩
  unfold symOf
  apply compose_adj
  · apply compose_adj _ _ (rotateIso_adj _)
    split <;> first | exact reflection_adj | exact identity_adj
  · exact translated_adj _ _ _

def CheckStep (S : Finset C) (out : Fin m → Finset C) (ws : List (Entry m)) : Prop :=
  near S ⊆ (ws.map Prod.fst).toFinset ∧
  ∀ w ∈ ws, mapH (symOf w) (out w.2.1) = insert w.1 S

lemma extendShape (H S : Finset C) (hb : IsBenzenoid H) (hs : ContainsShape H S)
    (hn : 0 < S.card) (ht : S.card < H.card)
    (out : Fin m → Finset C) (ws : List (Entry m)) (hc : CheckStep S out ws) :
    ∃ j, ContainsShape H (out j) := by
  obtain ⟨f,hf,hsub⟩ := hs
  obtain ⟨c,hcS,hnew⟩ := extendOnce H S hb f hf hsub hn ht
  obtain ⟨w,hw,hc'⟩ := List.mem_map.mp (List.mem_toFinset.mp (hc.1 hcS))
  refine ⟨w.2.1, compose (symOf w) f, compose_adj _ _ (symOf_preserves w) hf, ?_⟩
  rw [map_compose, hc.2 w hw, hc']
  exact hnew

lemma finishShape (H S : Finset C) (hs : ContainsShape H S) (ht : S.card = H.card) :
    ∃ e : Iso, AdjPres e ∧ mapH e S = H := by
  obtain ⟨e,ha,he⟩ := hs
  refine ⟨e,ha,Finset.eq_of_subset_of_card_le he ?_⟩
  rw [mapH, Finset.card_map, ht]

lemma verts_card (e : Iso) (H : Finset C) :
    (verts (mapH e H)).card = (verts H).card := by
  simpa using (Fintype.card_congr (vertsIso e H)).symm

end SevenCell
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureIsoCompose105
namespace SevenCell

-- From one four-cell rhombus, grow by three successive edge-neighbours.
-- Each displayed transition is checked against every unoccupied neighbour.
def S4 (_ : Fin 1) : Finset C := HB

def S5 : Fin 3 → Finset C :=
  ![{(0,0),(0,1),(0,2),(1,(-1)),(1,0)},
   {(0,0),(0,1),(0,2),(1,0),(1,1)},
   {(0,0),(0,1),(1,(-1)),(1,0),(2,0)}]

def S6 : Fin 17 → Finset C :=
  ![{(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,0)},
   {(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)},
   {(0,0),(0,1),(0,2),(1,(-2)),(1,(-1)),(1,0)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,2)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,(-2))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,(-1))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,0)},
   {(0,0),(0,1),(0,2),(1,0),(1,1),(2,(-1))},
   {(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-3))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-2))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,0)},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(2,(-2)),(2,(-1))},
   {(0,0),(0,1),(1,(-1)),(1,0),(1,1),(2,(-1))},
   {(0,0),(0,1),(1,(-1)),(1,0),(2,0),(3,0)},
   {(0,0),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,(-1))}]

def S7 : Fin 78 → Finset C :=
  ![{(0,0),(0,1),(0,2),(0,3),(0,4),(1,(-1)),(1,0)},
   {(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)},
   {(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2)},
   {(0,0),(0,1),(0,2),(0,3),(1,(-2)),(1,(-1)),(1,0)},
   {(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,0),(1,1)},
   {(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,0),(1,2)},
   {(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,0),(1,3)},
   {(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,0),(2,(-2))},
   {(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,0),(2,(-1))},
   {(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,0),(2,0)},
   {(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,1),(1,2)},
   {(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)},
   {(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,(-1))},
   {(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0)},
   {(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1)},
   {(0,0),(0,1),(0,2),(0,4),(1,1),(1,2),(1,3)},
   {(0,0),(0,1),(0,2),(1,(-2)),(1,(-1)),(1,0),(2,(-3))},
   {(0,0),(0,1),(0,2),(1,(-2)),(1,(-1)),(1,0),(2,(-2))},
   {(0,0),(0,1),(0,2),(1,(-2)),(1,(-1)),(1,0),(2,(-1))},
   {(0,0),(0,1),(0,2),(1,(-2)),(1,(-1)),(1,0),(2,0)},
   {(0,0),(0,1),(0,2),(1,(-2)),(1,(-1)),(1,1),(1,2)},
   {(0,0),(0,1),(0,2),(1,(-2)),(1,(-1)),(2,(-3)),(2,(-2))},
   {(0,0),(0,1),(0,2),(1,(-2)),(1,(-1)),(2,(-2)),(2,(-1))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1),(2,(-2))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1),(2,(-1))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1),(2,0)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1),(2,1)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,2),(2,(-2))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,2),(2,(-1))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,2),(2,0)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,2),(2,1)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,2),(2,2)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,(-3)),(2,(-2))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,(-2)),(2,0)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,(-1)),(2,0)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,(-1)),(3,(-2))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,(-1)),(3,(-1))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,0),(2,1)},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,0),(3,(-1))},
   {(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,0),(3,0)},
   {(0,0),(0,1),(0,2),(1,0),(1,1),(2,(-2)),(2,(-1))},
   {(0,0),(0,1),(0,2),(1,0),(1,1),(2,(-1)),(2,1)},
   {(0,0),(0,1),(0,2),(1,0),(1,1),(2,(-1)),(3,(-2))},
   {(0,0),(0,1),(0,2),(1,0),(1,1),(2,(-1)),(3,(-1))},
   {(0,0),(0,1),(0,2),(1,0),(2,(-1)),(2,0),(3,(-1))},
   {(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(2,(-1))},
   {(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(2,2)},
   {(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,2)},
   {(0,0),(0,1),(0,3),(1,1),(1,2),(2,1),(2,2)},
   {(0,0),(0,1),(1,(-3)),(1,(-2)),(1,(-1)),(1,0),(2,(-4))},
   {(0,0),(0,1),(1,(-3)),(1,(-2)),(1,(-1)),(1,0),(2,(-3))},
   {(0,0),(0,1),(1,(-3)),(1,(-2)),(1,(-1)),(1,0),(2,(-2))},
   {(0,0),(0,1),(1,(-3)),(1,(-2)),(1,(-1)),(1,0),(2,0)},
   {(0,0),(0,1),(1,(-3)),(1,(-2)),(1,(-1)),(2,(-4)),(2,(-3))},
   {(0,0),(0,1),(1,(-3)),(1,(-2)),(1,(-1)),(2,(-3)),(2,(-2))},
   {(0,0),(0,1),(1,(-3)),(1,(-2)),(1,(-1)),(2,(-2)),(2,(-1))},
   {(0,0),(0,1),(1,(-3)),(1,(-1)),(1,0),(2,(-3)),(2,(-2))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,(-3))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,(-2))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,(-1))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,0)},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-3)),(2,(-2))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-3)),(2,0)},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-2)),(2,0)},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-1)),(2,0)},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-1)),(3,(-1))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,0),(3,(-1))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,0),(3,0)},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(1,1),(2,(-2)),(2,(-1))},
   {(0,0),(0,1),(1,(-2)),(1,(-1)),(2,(-2)),(2,(-1)),(3,(-3))},
   {(0,0),(0,1),(1,(-1)),(1,0),(1,1),(2,(-1)),(2,0)},
   {(0,0),(0,1),(1,(-1)),(1,0),(2,0),(2,1),(3,(-1))},
   {(0,0),(0,1),(1,(-1)),(1,0),(2,0),(2,1),(3,0)},
   {(0,0),(0,1),(1,(-1)),(1,0),(2,0),(3,0),(3,1)},
   {(0,0),(0,1),(1,(-1)),(1,0),(2,0),(3,0),(4,0)},
   {(0,0),(0,2),(1,0),(1,1),(2,(-1)),(2,0),(3,0)},
   {(0,0),(1,(-3)),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,(-1))},
   {(0,0),(1,(-3)),(1,(-2)),(1,(-1)),(2,(-2)),(2,(-1)),(3,(-1))}]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma size4 : ∀ j, (S4 j).card = 4 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def growth4 : Fin 1 → List (Entry 3) :=
  ![[(((-1),0),0,1,false,0,0,true),(((-1),1),1,0,true,0,0,false),(((-1),2),2,1,false,0,0,true),((0,(-1)),0,1,true,0,0,true),((0,2),1,0,false,0,0,true),((1,(-1)),1,0,false,0,0,false),((1,2),0,1,true,0,0,false),((2,(-1)),2,1,false,0,0,false),((2,0),1,0,true,0,0,true),((2,1),0,1,false,0,0,false)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover4 : ∀ j, CheckStep (S4 j) S5 (growth4 j) := by
  unfold CheckStep
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma size5 : ∀ j, (S5 j).card = 5 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def growth5 : Fin 3 → List (Entry 17) :=
  ![[(((-1),0),12,0,false,0,(-1),false),(((-1),1),8,2,true,(-1),0,false),(((-1),2),11,0,false,0,(-1),false),(((-1),3),10,0,false,0,(-1),false),((0,(-1)),1,0,false,0,(-1),true),((0,3),0,0,false,0,0,true),((1,(-2)),2,0,false,0,0,true),((1,1),3,0,false,0,0,true),((1,2),4,0,false,0,0,true),((2,(-2)),5,0,false,0,0,true),((2,(-1)),6,0,false,0,0,true),((2,0),7,0,false,0,0,true)],
   [(((-1),0),6,1,false,0,0,true),(((-1),1),14,1,false,0,0,true),(((-1),2),14,0,false,0,0,false),(((-1),3),6,2,true,0,1,true),((0,(-1)),1,1,true,0,1,true),((0,3),1,0,false,0,0,true),((1,(-1)),3,0,false,0,0,true),((1,2),3,1,true,0,1,true),((2,(-1)),8,0,false,0,0,true),((2,0),9,0,false,0,0,true),((2,1),8,1,true,0,1,true)],
   [(((-1),0),16,0,true,1,(-1),true),(((-1),1),8,2,false,0,(-1),false),(((-1),2),12,2,true,0,(-1),false),((0,(-1)),8,1,true,0,0,true),((0,2),7,0,false,0,0,true),((1,(-2)),12,0,false,0,0,true),((1,1),14,1,false,0,0,false),((2,(-2)),7,2,true,0,(-1),false),((2,(-1)),14,0,true,1,(-1),true),((2,1),13,1,true,1,0,false),((3,(-1)),13,2,false,2,(-1),true),((3,0),15,0,false,0,0,true)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover5 : ∀ j, CheckStep (S5 j) S6 (growth5 j) := by
  unfold CheckStep
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma size6 : ∀ j, (S6 j).card = 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def growth6 : Fin 17 → List (Entry 78) :=
  ![[(((-1),0),52,0,false,0,(-1),false),(((-1),1),42,2,true,(-1),0,false),(((-1),2),51,0,false,0,(-1),false),(((-1),3),50,0,false,0,(-1),false),(((-1),4),49,0,false,0,(-1),false),((0,(-1)),1,0,false,0,(-1),true),((0,4),0,0,false,0,0,true),((1,(-2)),3,0,false,0,0,true),((1,1),4,0,false,0,0,true),((1,2),5,0,false,0,0,true),((1,3),6,0,false,0,0,true),((2,(-2)),7,0,false,0,0,true),((2,(-1)),8,0,false,0,0,true),((2,0),9,0,false,0,0,true)],
   [(((-1),0),35,1,false,0,0,true),(((-1),1),60,0,false,0,0,false),(((-1),2),59,0,false,0,0,false),(((-1),3),58,0,false,0,0,false),(((-1),4),57,0,false,0,0,false),((0,(-1)),2,0,false,0,(-1),true),((0,4),1,0,false,0,0,true),((1,(-1)),4,0,false,0,0,true),((1,2),11,0,false,0,0,true),((1,3),10,1,true,0,2,true),((2,(-1)),12,0,false,0,0,true),((2,0),13,0,false,0,0,true),((2,1),14,0,false,0,0,true)],
   [(((-1),0),19,0,false,0,(-1),false),(((-1),1),18,0,false,0,(-1),false),(((-1),2),17,0,false,0,(-1),false),(((-1),3),16,0,false,0,(-1),false),((0,(-2)),15,1,true,0,1,true),((0,(-1)),4,0,false,0,(-1),true),((0,3),3,0,false,0,0,true),((1,(-3)),3,0,false,0,(-1),false),((1,1),4,0,false,0,0,false),((1,2),15,1,true,0,(-2),false),((2,(-3)),16,0,false,0,0,true),((2,(-2)),17,0,false,0,0,true),((2,(-1)),18,0,false,0,0,true),((2,0),19,0,false,0,0,true)],
   [(((-1),0),26,0,false,0,0,false),(((-1),1),25,0,false,0,0,false),(((-1),2),24,0,false,0,0,false),(((-1),3),23,0,false,0,0,false),((0,(-1)),11,0,false,0,(-1),true),((0,3),4,0,false,0,0,true),((1,(-2)),4,0,false,0,0,false),((1,2),11,0,false,0,1,false),((2,(-2)),23,0,false,0,0,true),((2,(-1)),24,0,false,0,0,true),((2,0),25,0,false,0,0,true),((2,1),26,0,false,0,0,true)],
   [(((-1),0),45,1,true,0,(-1),false),(((-1),1),43,2,true,(-1),0,false),(((-1),2),44,1,false,(-1),1,false),(((-1),3),46,1,true,0,(-1),false),((0,(-1)),10,1,true,0,1,true),((0,3),5,0,false,0,0,true),((1,(-2)),15,1,true,0,(-2),false),((1,1),11,0,false,0,1,false),((1,3),20,1,true,0,1,true),((2,(-2)),27,0,false,0,0,true),((2,(-1)),28,0,false,0,0,true),((2,0),29,0,false,0,0,true),((2,1),30,0,false,0,0,true),((2,2),31,0,false,0,0,true)],
   [(((-1),0),77,1,true,(-1),(-1),true),(((-1),1),12,2,true,(-1),0,false),(((-1),2),17,2,true,0,(-1),false),(((-1),3),32,2,true,0,(-1),false),((0,(-1)),12,0,false,0,(-1),true),((0,3),7,0,false,0,0,true),((1,(-2)),17,0,false,0,0,true),((1,1),23,0,false,0,0,true),((1,2),27,0,false,0,0,true),((2,(-3)),32,0,false,0,0,true),((2,(-1)),23,2,true,0,(-1),false),((2,0),33,0,false,0,0,true),((3,(-3)),7,2,true,0,(-1),false),((3,(-2)),27,2,true,0,(-1),false)],
   [(((-1),0),65,0,true,1,(-1),true),(((-1),1),26,2,false,0,(-1),false),(((-1),2),58,2,true,0,(-1),false),(((-1),3),54,2,true,(-1),2,true),((0,(-1)),13,0,false,0,(-1),true),((0,3),8,0,false,0,0,true),((1,(-2)),18,0,false,0,0,true),((1,1),24,0,false,0,0,true),((1,2),28,0,false,0,0,true),((2,(-2)),23,2,true,0,(-1),false),((2,0),34,0,false,0,0,true),((3,(-2)),35,0,false,0,0,true),((3,(-1)),36,0,false,0,0,true)],
   [(((-1),0),75,2,true,1,0,true),(((-1),1),41,2,false,0,(-1),false),(((-1),2),63,2,true,0,(-1),false),(((-1),3),48,2,false,(-1),2,true),((0,(-1)),14,0,false,0,(-1),true),((0,3),9,0,false,0,0,true),((1,(-2)),19,0,false,0,0,true),((1,1),25,0,false,0,0,true),((1,2),29,0,false,0,0,true),((2,(-2)),33,0,false,0,0,true),((2,(-1)),34,0,false,0,0,true),((2,1),37,0,false,0,0,true),((3,(-1)),38,0,false,0,0,true),((3,0),39,0,false,0,0,true)],
   [(((-1),0),65,2,true,0,1,true),(((-1),1),64,2,false,(-1),0,false),(((-1),2),59,2,true,0,1,true),(((-1),3),18,2,true,0,1,true),((0,(-1)),14,1,true,0,1,true),((0,3),12,0,false,0,0,true),((1,(-1)),24,0,false,0,0,true),((1,2),26,1,true,0,1,true),((2,(-2)),40,0,false,0,0,true),((2,0),25,2,true,1,0,true),((2,1),41,0,false,0,0,true),((3,(-2)),42,0,false,0,0,true),((3,(-1)),43,0,false,0,0,true)],
   [(((-1),0),13,1,false,1,0,true),(((-1),1),25,0,true,0,0,true),(((-1),2),25,2,false,0,1,true),(((-1),3),13,2,true,1,0,true),((0,(-1)),13,1,true,0,1,true),((0,3),13,0,false,0,0,true),((1,(-1)),25,0,false,0,0,true),((1,2),25,1,true,0,1,true),((2,(-1)),25,2,true,1,0,true),((2,1),25,1,false,1,0,true),((3,(-1)),13,2,false,0,1,true),((3,0),13,0,true,0,0,true)],
   [(((-1),0),48,2,false,1,(-3),false),(((-1),1),54,2,true,1,(-3),false),(((-1),2),32,2,true,0,0,true),((0,(-2)),46,1,true,0,0,true),((0,(-1)),23,0,false,0,(-1),true),((0,2),16,0,false,0,0,true),((1,(-3)),50,0,false,0,0,true),((1,1),57,0,false,0,0,true),((2,(-4)),53,0,false,1,(-4),false),((2,(-2)),61,0,false,0,0,true),((2,(-1)),40,2,true,1,(-1),true),((2,0),62,0,false,0,0,true),((3,(-4)),21,2,true,1,(-3),false),((3,(-3)),56,2,true,0,0,true)],
   [(((-1),0),63,2,true,0,0,true),(((-1),1),58,2,true,0,0,true),(((-1),2),17,2,true,0,0,true),((0,(-2)),44,1,false,1,(-2),true),((0,(-1)),24,0,false,0,(-1),true),((0,2),17,0,false,0,0,true),((1,(-3)),51,0,false,0,0,true),((1,1),58,0,false,0,0,true),((2,(-3)),61,0,false,0,0,true),((2,(-1)),24,2,true,1,(-1),true),((2,0),63,0,false,0,0,true),((3,(-3)),51,2,true,0,0,true),((3,(-2)),44,0,true,1,(-2),true)],
   [(((-1),0),75,2,true,(-1),(-1),false),(((-1),1),65,0,true,(-1),0,false),(((-1),2),77,1,true,1,0,false),((0,(-2)),45,1,true,0,0,true),((0,(-1)),26,0,false,0,(-1),true),((0,2),19,0,false,0,0,true),((1,(-3)),52,0,false,0,0,true),((1,1),60,0,false,0,0,true),((2,(-3)),62,0,false,0,0,true),((2,(-2)),63,0,false,0,0,true),((2,(-1)),64,0,false,0,0,true),((2,1),55,1,true,1,0,false),((3,(-1)),66,0,false,0,0,true),((3,0),67,0,false,0,0,true)],
   [(((-1),0),71,1,false,1,(-2),true),(((-1),1),72,1,true,1,(-2),false),(((-1),2),47,2,false,(-1),1,true),((0,(-2)),38,1,false,1,(-2),true),((0,(-1)),34,0,false,0,(-1),true),((0,2),22,0,false,0,0,true),((1,(-3)),55,0,false,0,0,true),((1,0),24,2,true,1,(-1),true),((1,1),68,0,false,0,0,true),((2,(-3)),40,0,false,1,(-2),false),((2,0),37,1,true,1,(-2),false),((3,(-3)),69,0,false,0,0,true),((3,(-2)),43,0,true,1,(-2),true),((3,(-1)),66,1,false,1,(-2),true)],
   [(((-1),0),64,0,true,1,(-1),true),(((-1),1),25,2,false,0,(-1),false),(((-1),2),59,2,true,0,(-1),false),((0,(-1)),25,1,true,0,0,true),((0,2),24,0,false,0,0,true),((1,(-2)),59,0,false,0,0,true),((1,2),60,1,true,0,0,true),((2,(-2)),24,2,true,0,(-1),false),((2,0),70,0,false,0,0,true),((2,1),34,1,false,0,0,false),((3,(-2)),60,2,false,0,(-1),false),((3,(-1)),34,0,true,1,(-1),true)],
   [(((-1),0),76,0,true,(-1),0,false),(((-1),1),42,2,false,0,(-1),false),(((-1),2),67,2,true,0,(-1),false),((0,(-1)),42,1,true,0,0,true),((0,2),39,0,false,0,0,true),((1,(-2)),67,0,false,0,0,true),((1,1),60,0,true,0,0,false),((2,(-2)),39,2,true,0,(-1),false),((2,(-1)),60,1,false,1,(-1),true),((2,1),72,0,false,0,0,true),((3,(-1)),72,2,true,0,(-1),false),((3,1),73,0,false,0,0,true),((4,(-1)),73,2,true,0,(-1),false),((4,0),74,0,false,0,0,true)],
   [(((-1),0),75,2,false,0,(-2),false),(((-1),1),75,0,true,0,0,false),((0,(-2)),69,1,false,0,(-2),true),((0,(-1)),59,1,true,0,(-1),true),((0,1),59,0,false,0,0,true),((0,2),69,2,true,0,1,true),((1,(-3)),76,0,false,0,0,true),((1,2),76,0,false,1,(-2),false),((2,(-3)),69,2,true,1,(-3),false),((2,(-2)),59,0,false,1,(-2),false),((2,0),59,1,true,1,(-1),false),((2,1),69,1,false,1,0,false),((3,(-2)),75,0,true,1,(-2),true),((3,(-1)),75,2,false,1,0,true)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cover6 : ∀ j, CheckStep (S6 j) S7 (growth6 j) := by
  unfold CheckStep
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma size7 : ∀ j, (S7 j).card = 7 := by decide +kernel

theorem exhaust (H : Finset C) (hb : IsBenzenoid H) (h7 : H.card = 7)
    (hp : HasSharedPair H) : ∃ j, ∃ e : Iso, AdjPres e ∧ mapH e (S7 j) = H := by
  have h4 : ContainsShape H (S4 0) := rhombus H hp
  obtain ⟨i,h5⟩ := extendShape H (S4 0) hb h4 (by rw [size4]; decide)
    (by rw [size4,h7]; decide) S5 (growth4 0) (cover4 0)
  obtain ⟨j,h6⟩ := extendShape H (S5 i) hb h5 (by rw [size5]; decide)
    (by rw [size5,h7]; decide) S6 (growth5 i) (cover5 i)
  obtain ⟨k,hk⟩ := extendShape H (S6 j) hb h6 (by rw [size6]; decide)
    (by rw [size6,h7]; decide) S7 (growth6 j) (cover6 j)
  exact ⟨k,finishShape _ _ hk ((size7 k).trans h7.symm)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem small : ∀ j, (verts (S7 j)).card ≤ 25 → j=11 ∨ j=24 ∨ j=25 ∨ j=70 := by
  decide +kernel

end SevenCell
end

-- A loss at a frequency and at its negative agree. Keep the integer frequency
-- as the lookup key and expand just the three vectors of a proposed split.
-- No allocation is trusted. Each is checked in the original exponent lattice.
noncomputable section
open HuckelGramAllRows73 HuckelAssignmentTable68 HuckelGramLoss73
open HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyBase77
open HuckelGramPacked74 HuckelGramFixed73 HuckelCoefficientTable68 HuckelAssignmentCert68
open HuckelEdgePhase68 HuckelThreeHex60 HuckelVectorCertificate68
namespace SevenLoss
variable {n r : ℕ}

def digits (rad len k : ℕ) : List ℤ :=
  HuckelWidePack74.unpack rad len (HuckelWidePack74.offset rad len + k)

def signed (rad len : ℕ) (k : ℤ) : List ℤ :=
  let u := digits rad len k.natAbs
  if k < 0 then u.map Neg.neg else u

def splitOK (rad len : ℕ) (a : Allocation ℤ) : Prop :=
  signed rad len a.1 = List.zipWith (·+·) (signed rad len a.2.1) (signed rad len a.2.2.1)

instance (rad len : ℕ) (a : Allocation ℤ) : Decidable (splitOK rad len a) := by
  unfold splitOK
  infer_instance

lemma unpackLength (rad len k : ℕ) : (HuckelWidePack74.unpack rad len k).length = len := by
  induction len generalizing k with
  | zero => rfl
  | succ l ih => rw [HuckelWidePack74.unpack, List.length_cons, ih]

lemma signedLength (rad len : ℕ) (k : ℤ) : (signed rad len k).length = len := by
  simp [signed, digits]
  split <;> simp [unpackLength]

def debit (xs : Table ℤ) : Table ℕ :=
  xs.map (fun p => (p.1.natAbs, -p.2))

/-- Keep just the nonzero terms of this coefficient. The debit list is
folded directly into that sparse table. Repeated keys are allowed. -/
def balance (xs : Table ℕ) (cs : List (Allocation ℤ)) : Table ℕ :=
  (debit (certificateRows cs [])).foldl (fun t p => add p.1 p.2 t) (nonzero xs)

lemma debit_eval (θ : Fin n → Fin n → ℝ) (es : List (Fin n × Fin n)) (rad : ℕ) (xs : Table ℤ) :
    eval (fun i => loss (vecPhase θ es (digits rad es.length i))) (debit xs) =
    - eval (fun i => loss (vecPhase θ es (signed rad es.length i))) xs := by
  induction xs with
  | nil => simp [eval, debit]
  | cons p xs ih =>
    have eq : loss (vecPhase θ es (signed rad es.length p.1)) =
        loss (vecPhase θ es (digits rad es.length p.1.natAbs)) := by
      unfold signed
      dsimp only
      split
      · exact loss_neg θ es _
      · rfl
    rw [show debit (p::xs) = (p.1.natAbs,-p.2) :: debit xs from rfl]
    simp only [eval, List.map_cons, List.sum_cons, Int.cast_neg, eq] at ih ⊢
    rw [ih]
    ring

lemma sparse_nonneg (θ : Fin n → Fin n → ℝ) (es : List (Fin n × Fin n))
    (rad : ℕ) (t : PTable) (k : ℕ) (cs : List (Allocation ℤ))
    (ha : ∀ a∈cs, splitOK rad es.length a)
    (hc : ∀ p∈balance (select k t) cs, 0 ≤ p.2) :
    0 ≤ eval (fun w => loss (vecPhase θ es w)) (decodePoly es rad t k) := by
  have hp := certificate_nonneg (fun x => vecPhase θ es (signed rad es.length x))
    (fun _ => vecPhase_unit _ _ _) cs [] (by
      intro a h
      have e := ha a h
      unfold splitOK at e
      rw [e]
      exact phase_add θ es _ _ (signedLength _ _ _) (signedLength _ _ _)) (by simp)
  have hb := residual_nonneg (fun x => vecPhase θ es (digits rad es.length x))
    (fun _ => vecPhase_unit _ _ _) _ hc
  rw [balance, eval_fold, eval_nonzero, debit_eval] at hb
  have he : eval (fun w => loss (vecPhase θ es w)) (decodePoly es rad t k) =
      eval (fun i => loss (vecPhase θ es (digits rad es.length i))) (select k t) := by
    simp [decodePoly, eval, List.map_map, Function.comp_def, canon_loss, digits]
  rw [he]
  exact le_trans hp (sub_nonneg.mp (by rw [sub_eq_add_neg]; exact hb))

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391768
-- Adapt the final Gram identity to the integer ledger above.
theorem certified (A:Fin r→Fin r→Prop) (opts:Fin r→List (Fin r))
    (hopts:∀ i j,j∈opts i↔j=i∨A j i) (hn:∀ i,(opts i).Nodup)
    (d:Fin r→ℕ) (θ:Fin n→Fin n→ℝ) (es:List (Fin n×Fin n)) (w:Fin r→Fin r→List ℤ)
    (hw:∀ i j,(w i j).length=es.length) (hb:∀ i j,∀ z∈w i j,-1≤ z∧z≤1) (z:Fin r→Fin r→ℂ)
    (hz:∀ i j,z j i=vecPhase θ es (w i j)) (hdiag:∀ i,z i i=1) (k:ℕ)
    (expected:PTable) (hTab:(packedPoly d opts es w).Perm expected)
    (as:List (Allocation ℤ)) (hA:∀ a∈as,splitOK r es.length a)
    (hR:∀ p∈balance (select k expected) as,0≤ p.2):
    0≤ HuckelGramLoss73.lossCoeff A (fun i=>(d i:ℝ)) z k:=by
  rw [←eval_allRows A opts hopts hn d θ es w hw z hz hdiag k,←eval_packed d opts es w hw hb θ k]
  have hperm:(decoded d opts es w k).Perm (decodePoly es r expected k):=by
    rw [←decodePoly_eq]
    exact ((hTab.map (fun p=> (p.1,coefAt p.2 k))).map (fun p=>(HuckelAssignmentTable68.canon (HuckelWidePack74.unpack r es.length (HuckelWidePack74.offset r es.length+p.1)),p.2)))
  have heval:eval (fun w=>loss (vecPhase θ es w)) (decoded d opts es w k)=eval (fun w=>loss (vecPhase θ es w)) (decodePoly es r expected k):=
    (hperm.map _).sum_eq
  rw [heval]
  exact sparse_nonneg θ es r expected k as hA hR
end SevenLoss
end

section
open HuckelGramMemo105 HuckelTableRel105 HuckelCoefficientTable68
namespace SevenGram

/-- Merge lists of Fourier modes, coalescing equal keys. A spent budget
only stops coalescence. The equality of sums and supports is unconditional,
even if the inputs are out of order or contain repeated keys. -/
def combine : ℕ → STable → STable → STable
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | m+1, (x,u)::a, (y,v)::b =>
    if x = y then (x,u+v) :: combine m a b
    else if x < y then (x,u) :: combine m a ((y,v)::b)
    else (y,v) :: combine m ((x,u)::a) b

lemma eval_cons (f : ℤ → ℝ) (x u : ℤ) (a : STable) :
    eval f ((x,u)::a) = (u:ℝ)*f x + eval f a := rfl

lemma combine_eval (f : ℤ → ℝ) (m : ℕ) (a b : STable) :
    eval f (combine m a b) = eval f a + eval f b := by
  induction m generalizing a b with
  | zero => exact eval_append f _ _
  | succ m ih =>
    rcases a with _ | ⟨⟨x,u⟩,a⟩
    · simp [combine, eval]
    rcases b with _ | ⟨⟨y,v⟩,b⟩
    · simp [combine, eval]
    rw [combine]
    split_ifs with h
    · subst y
      rw [eval_cons,ih,eval_cons,eval_cons,Int.cast_add]
      ring
    · simp only [eval_cons,ih]
      ring
    · simp only [eval_cons,ih]
      ring

lemma key_cons (k x u : ℤ) (a : STable) :
    k ∈ support ((x,u)::a) ↔ k=x ∨ k ∈ support a := List.mem_cons

lemma combine_support (k : ℤ) (m : ℕ) (a b : STable) :
    k ∈ support (combine m a b) ↔ k ∈ support a ∨ k ∈ support b := by
  induction m generalizing a b with
  | zero => simp [combine, support]
  | succ m ih =>
    rcases a with _ | ⟨⟨x,u⟩,a⟩
    · simp [combine, support]
    rcases b with _ | ⟨⟨y,v⟩,b⟩
    · simp [combine, support]
    rw [combine]
    split_ifs with h
    · subst y
      simp only [key_cons, ih]
      tauto
    · simp only [key_cons, ih]
      tauto
    · simp only [key_cons, ih]
      tauto

theorem combine_related (m : ℕ) (a b : STable) : Related (combine m a b) (a++b) := by
  constructor
  · intro f
    rw [combine_eval, eval_append]
  · intro k
    rw [combine_support]
    simp [support]

end SevenGram
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391768
-- The dynamic-programming invariant and trie are retained. At each branch
-- combine equal frequencies during the merge in place of a new linear search.
section
open HuckelGramMemo105 HuckelTableRel105 HuckelGramScalarTree105 HuckelCoefficientTable68
open HuckelAssignmentEnum68 HuckelBitEnum70 HuckelGramPolyScalar78
open HuckelGramMemoTrie106 (Index get get_mem make make_good)
namespace SevenGram
def foldTerms {A:Type} (f:A→Option STable):List A→Option STable
  | []=>some []
  | x::xs=>do
    let a←f x
    let as←foldTerms f xs
    pure (combine (a.length+as.length) a as)
lemma fold_related {A:Type} (f:A→Option STable) (g:A→STable) (xs:List A) (t:STable)
    (h:foldTerms f xs=some t)
    (hs:∀ x∈xs,∀ a,f x=some a→Related a (g x)):
    Related t (xs.flatMap g):=by
  induction xs generalizing t with
  | nil=>simp [foldTerms] at h;subst t;exact rel_refl _
  | cons x xs ih=>
    cases hx:f x with
    | none=>simp [foldTerms,hx] at h
    | some a=>
      cases hr:foldTerms f xs with
      | none=>simp [foldTerms,hx,hr] at h
      | some as=>
        have he:t=combine (a.length+as.length) a as:=by simpa [foldTerms,hx,hr] using h.symm
        subst t
        apply rel_trans (combine_related _ _ _)
        exact rel_append (hs x (by simp) a hx) (ih as hr (fun y hy b hb=>hs y (by simp [hy]) b hb))
variable {n:ℕ}
def calcRow (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (row:Row (Fin n)×ℕ)
    (old:Index) (k:Key):Option STable:=
  let ((i,o),suffix):=row
  let (used,req):=k
  if req&&&suffix≠req then some [] else
    foldTerms (fun x=> (get (2^x.val|||used,clear req x) (2^x.val|||used) old).map
      (shiftScale (fun y=>w i x+y) (factor B d i x used))) (o.filter (fun x=>!(used.testBit x.val)))
theorem calc_sound (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (row:Row (Fin n)×ℕ) (rs:List (Row (Fin n)×ℕ))
    (old:Index) (used req:ℕ) (t:STable)
    (hOld:∀ u v a,get (u,v) u old=some a→Related a (tree B d w rs u v))
    (h:calcRow B d w row old (used,req)=some t):
    Related t (tree B d w (row::rs) used req):=by
  obtain ⟨⟨i,o⟩,suffix⟩:=row
  by_cases hc:req&&&suffix≠req
  · simp [calcRow,hc] at h
    subst t
    simpa [tree,hc] using (rel_refl ([]:STable))
  · let f:Fin n→Option STable:=fun x=>(get (2^x.val|||used,clear req x) (2^x.val|||used) old).map
        (shiftScale (fun y=>w i x+y) (factor B d i x used))
    let g:Fin n→STable:=fun x=>shiftScale (fun y=>w i x+y) (factor B d i x used)
        (tree B d w rs (2^x.val|||used) (clear req x))
    let xs:=o.filter (fun x=>!(used.testBit x.val))
    have ht : foldTerms f xs = some t := by
      simp only [calcRow, if_neg hc] at h
      exact h
    rw [tree, if_neg hc]
    apply fold_related f g xs t ht
    intro x hx a ha
    unfold f at ha
    cases hl:get (2^x.val|||used,clear req x) (2^x.val|||used) old with
    | none=>simp [hl] at ha
    | some z=>
      have hz:a=shiftScale (fun y=>w i x+y) (factor B d i x used) z:=by simpa [hl] using ha.symm
      subst a
      exact rel_shiftScale _ _ (hOld _ _ z hl)
def leafTable (k:Key):Option STable:=some (if k.2=0 then [(0,1)] else [])
def layers (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ):
    List (Row (Fin n)×ℕ)→List (List Key)→Option Layer
  | [],[ks]=>build leafTable ks
  | r::rs,ks::rest=>do
    let old←layers B d w rs rest
    build (calcRow B d w r (make n old)) ks
  | _,_=>none
theorem layer_sound (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ))
    (plan:List (List Key)) (L:Layer) (h:layers B d w rs plan=some L):
    ∀ u v a,((u,v),a)∈L→Related a (tree B d w rs u v):=by
  induction rs generalizing plan L with
  | nil=>
    cases plan with
    | nil=>simp [layers] at h
    | cons ks rest=>
      cases rest with
      | cons k rest=>simp [layers] at h
      | nil=>
        intro u v a ha
        have hh:=build_mem leafTable ks L h (u,v) a ha
        have he:a=(if v=0 then [(0,1)] else []) := by simpa [leafTable] using hh.symm
        subst a
        simpa [tree] using rel_refl (if v=0 then ([(0,1)]:STable) else [])
  | cons r rs ih=>
    cases plan with
    | nil=>simp [layers] at h
    | cons ks rest=>
      cases he:layers B d w rs rest with
      | none=>simp [layers,he] at h
      | some old=>
        have hl:build (calcRow B d w r (make n old)) ks=some L:=by simpa [layers,he] using h
        intro u v a ha
        exact calc_sound B d w r rs (make n old) u v a
          (fun u v z hz=>(ih rest old he _ _ _ ) (get_mem old (u,v) u _ z (make_good n old) hz))
          (build_mem _ _ _ hl (u,v) a ha)
def compute (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ)) (req:ℕ) (plan:List (List Key)):Option (Table ℕ):=do
  let L←layers B d w rs plan
  let a←lookup (0,req) L
  pure (aggregate (shiftScale Int.natAbs 1 a))
theorem compute_perm (B:ℤ) (d:Fin n→ℕ) (w:Fin n→Fin n→ℤ) (rs:List (Row (Fin n)×ℕ)) (req:ℕ)
    (plan:List (List Key)) (t:Table ℕ) (h:compute B d w rs req plan=some t):
    (scalarFast B d w rs req).Perm t:=by
  cases hl:layers B d w rs plan with
  | none=>simp [compute,hl] at h
  | some L=>
    cases ha:lookup (0,req) L with
    | none=>simp [compute,hl,ha] at h
    | some a=>
      have he:t=aggregate (shiftScale Int.natAbs 1 a):=by simpa [compute,hl,ha] using h.symm
      subst t
      rw [scalarFast_of_tree]
      apply rel_perm _ (keys_nodup_aggregate _) (keys_nodup_aggregate _)
      apply rel_trans (rel_aggregate _)
      apply rel_trans _ (rel_symm (rel_aggregate _))
      exact rel_shiftScale _ _ (rel_symm (layer_sound B d w rs plan L hl 0 req a (lookup_mem _ _ _ ha)))
end SevenGram
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelPureIso74 HuckelPureIsoCompose105
open HuckelPureFaceAdj74 (neighbors mem_neighbors)
namespace SevenCell

/-- Number of cells with precisely four *cell* neighbours. -/
def four (H : Finset C) : ℕ :=
  (H.filter (fun c => (H ∩ neighbors c.1 c.2).card = 4)).card

lemma on_map (e : Iso) (S : Finset C) (c : C) :
    e.cell c ∈ mapH e S ↔ c ∈ S := Finset.mem_map' e.cell.toEmbedding

lemma neighbors_map (e : Iso) (ha : AdjPres e) (H : Finset C) (c : C) :
    mapH e H ∩ neighbors (e.cell c).1 (e.cell c).2 =
      mapH e (H ∩ neighbors c.1 c.2) := by
  ext y
  obtain ⟨x,rfl⟩ := e.cell.surjective y
  rw [Finset.mem_inter, on_map, on_map, Finset.mem_inter, mem_neighbors, mem_neighbors]
  exact and_congr_right fun _ => ha c x

lemma four_map (e : Iso) (ha : AdjPres e) (H : Finset C) :
    four (mapH e H) = four H := by
  have eq : (mapH e H).filter (fun c => (mapH e H ∩ neighbors c.1 c.2).card = 4) =
      mapH e (H.filter (fun c => (H ∩ neighbors c.1 c.2).card = 4)) := by
    ext y
    obtain ⟨x,rfl⟩ := e.cell.surjective y
    rw [Finset.mem_filter, on_map, on_map, Finset.mem_filter, neighbors_map e ha]
    simp only [mapH, Finset.card_map]
  rw [four, four, eq, mapH, Finset.card_map]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem branched : ∀ j, (verts (S7 j)).card = 26 → 2 ≤ four (S7 j) →
    j=4 ∨ j=13 ∨ j=23 ∨ j=26 ∨ j=58 := by decide +kernel

end SevenCell
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391768
-- Adapted block and gauge arguments, with new seven-cell certificates.
noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch4
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(0,3),(1,(-1)),(1,0),(1,1)}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),((-1),3,false),((-1),3,true),(0,(-2),false),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(0,3,true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true)]
def lidx:Fin 13→Fin 26:=![2,4,6,8,11,13,15,17,18,20,22,24,25]
def ridx:Fin 13→Fin 26:=![7,16,5,14,3,23,12,1,21,10,0,9,19]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[7,10],[4,7],[2,4],[0,2],[9,10,11],[6,7,9],[3,4,6],[1,2,3],[0,1],[11,12],[8,9,12],[5,6,8],[3,5]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2],[0,1,2,3],[0,1,2,3,4],[1,2,3,4,5,6],[2,3,4,6,7],[3,5,6,8],[3,4,5,6,7,8,9],[4,6,7,9,10],[5,6,8,9,12],[6,7,8,9,10,11,12],[7,9,10,11],[9,10,11,12],[8,9,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,8,3,0,0,0,0,0,0,0,0,0,0],[8,0,7,7,0,0,0,0,0,0,0,0,0],[3,7,0,7,2,0,0,0,0,0,0,0,0],[0,7,7,0,6,12,6,0,0,0,0,0,0],[0,0,2,6,0,0,6,1,0,0,0,0,0],[0,0,0,12,0,0,11,0,11,0,0,0,0],[0,0,0,6,6,11,0,5,11,5,0,0,0],[0,0,0,0,1,0,5,0,0,5,0,0,0],[0,0,0,0,0,11,11,0,0,10,0,0,10],[0,0,0,0,0,0,5,5,10,0,4,4,10],[0,0,0,0,0,0,0,0,0,4,0,4,0],[0,0,0,0,0,0,0,0,0,4,4,0,9],[0,0,0,0,0,0,0,0,10,10,0,9,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([2,2,3,3,3,2,3,3,2,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,11),(3,4),(5,17),(7,18),(19,20),(21,22),(23,25)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,13),(13,1),(1,2),(2,0)],[(12,13),(13,1)],[(12,13),(13,1),(1,2)],[(12,15),(15,3)],[(12,13),(13,1),(1,4)],[(12,15),(15,3),(3,6),(6,5)],[(12,15),(15,3),(3,6)],[(12,15),(15,3),(3,6),(6,5),(5,8),(8,7)],[(12,15),(15,3),(3,6),(6,5),(5,8)],[(12,13),(13,10),(10,11),(11,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,15),(15,14)],[(12,15)],[(12,15),(15,14),(14,17),(17,16)],[(12,15),(15,14),(14,17)],[(12,15),(15,14),(14,17),(17,16),(16,18)],[(12,13),(13,10),(10,22),(22,19)],[(12,13),(13,10),(10,11),(11,9),(9,20)],[(12,24),(24,21)],[(12,13),(13,10),(10,22)],[(12,24),(24,23)],[(12,24)],[(12,15),(15,14),(14,25)]]
def paths (i:Fin 26):List (Fin 26×Fin 26):=pathList[i.val]?.getD []
def w (i j:Fin 13):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 13,(Finset.univ.filter (fun x:Fin 13=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(387419787,(-729),387420516,2),(373071609,(-14348907),387420516,2),(14880347,531441,14348906,2),(14348879,(-28),14348907,2)],[(387419787,(-729),387420516,24),(373071609,(-14348907),387420516,24),(14880347,531441,14348906,28),(14348879,(-28),14348907,24)],[(387419788,14348178,373071610,2),(387419787,(-729),387420516,106),(387400833,14329953,373070880,2),(373071609,(-14348907),387420516,108),(373070881,(-14349636),387420517,2),(372540169,(-14880348),387420517,2),(372540168,(-14880348),387420516,2),(372540142,(-14880348),387420490,2),(14880347,531441,14348906,144),(14349608,(-373070880),387420488,2),(14348879,(-28),14348907,106)],[(387951228,531468,387419760,2),(387419788,(-728),387420516,14),(387419787,(-729),387420516,214),(387400833,(-19683),387420516,18),(386888346,(-532170),387420516,2),(373090563,(-14329953),387420516,2),(373071609,(-14348907),387420516,226),(373070881,28,373070853,14),(373052655,(-14367861),387420516,2),(372540169,(-531413),373071582,18),(372540168,(-14880348),387420516,16),(372540142,(-14880348),387420490,18),(14899301,531440,14367861,2),(14881076,531440,14349636,2),(14880347,531440,14348907,338),(14879618,531440,14348178,2),(14861393,531440,14329953,2),(14367833,(-28),14367861,2),(14349608,(-28),14349636,12),(14348879,(-28),14348907,216),(14329925,(-28),14329953,2)],[(387951228,531468,387419760,8),(387419788,28,387419760,32),(387419787,27,387419760,198),(387400834,(-702),387401536,2),(387400833,(-18927),387419760,50),(386888347,(-531413),387419760,2),(386888346,(-531414),387419760,8),(373090563,(-14348880),387439443,10),(373071609,27,373071582,220),(373070881,28,373070853,34),(373052655,(-18927),373071582,10),(373051927,28,373051899,2),(372540169,(-531413),373071582,54),(372540168,(-531414),373071582,40),(372540142,(-14880348),387420490,52),(372539413,(-531440),373070853,2),(14899301,531440,14367861,12),(14881076,531440,14349636,8),(14880347,531440,14348907,362),(14879618,(-1),14879619,8),(14861393,531440,14329953,12),(14368562,702,14367860,2),(14367833,(-28),14367861,8),(14349608,(-28),14349636,24),(14348879,(-28),14348907,202),(14329925,(-28),14329953,8)],[(387951228,(-729),387951957,8),(387932274,530712,387401562,2),(387419788,(-701),387420489,26),(387419787,27,387419760,76),(387400834,(-728),387401562,8),(387400833,(-19683),387420516,46),(386888347,(-531414),387419761,6),(386888346,(-531414),387419760,8),(386869392,(-702),386870094,2),(373090563,18953,373071610,12),(373071609,(-14348907),387420516,86),(373070881,(-14349609),387420490,32),(373052655,27,373052628,12),(373051927,(-14881049),387932976,8),(372559123,(-531414),373090537,2),(372559122,(-14861366),387420488,2),(372559096,(-14329224),386888320,2),(372540169,28,372540141,62),(372540168,(-14348880),386889048,4),(372540168,27,372540141,32),(372540142,(-14880348),387420490,54),(372539413,(-14349635),386889048,6),(372521215,(-14367861),386889076,2),(372521214,(-14899275),387420489,2),(372521188,(-531441),373052629,2),(14900030,18953,14881077,2),(14899301,18953,14880348,18),(14881076,(-1),14881077,8),(14880347,531440,14348907,152),(14879618,(-373071583),387951201,8),(14861393,(-18955),14880348,18),(14860664,531441,14329223,2),(14368562,(-373070880),387439442,6),(14367833,(-373051926),387419759,8),(14349608,(-28),14349636,18),(14348879,(-27),14348906,70),(14329925,(-18981),14348906,8)],[(387951228,550422,387400806,2),(387932274,(-19683),387951957,2),(387419788,(-702),387420490,6),(387419787,(-701),387420488,10),(387400834,(-702),387401536,6),(387400833,(-702),387401535,10),(386888347,(-551124),387439471,2),(386888346,(-531414),387419760,2),(386869393,(-532170),387401563,2),(386869392,27,386869365,2),(373090563,(-14861394),387951957,2),(373071609,(-14348880),387420489,10),(373070881,(-702),373071583,5),(373070881,(-701),373071582,3),(373052655,(-14348907),387401562,2),(373051927,(-18953),373070880,8),(372559123,28,372559095,4),(372559122,(-14880348),387439470,2),(372559096,(-14329952),386889048,4),(372540169,(-531413),373071582,20),(372540168,(-531414),373071582,10),(372540142,1,372540141,14),(372539413,18955,372520458,2),(372521215,(-14899302),387420517,4),(372521214,(-18927),372540141,2),(372521188,(-14899302),387420490,4),(372520459,(-551124),373071583,2),(14900030,(-373070853),387970883,2),(14899301,18981,14880320,4),(14881076,27,14881049,2),(14880347,531440,14348907,18),(14879618,530711,14348907,2),(14861393,(-18955),14880348,4),(14860664,(-18955),14879619,2),(14368562,18953,14349609,4),(14349608,(-373051926),387401534,4),(14348879,19655,14329224,4)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 211949 14 [(387970911,67325521285826535959296379267509042956889428290955683550275115772200),(387970884,201977516804119527608509086717567721736237760381268822023322099713598),(387970883,134650883747587759754082356797864824510044586967784707615568985318602),(387951957,336629671149475231205067398726094148028312534839158702796101821295600),(387951930,605938426951108240870627828515306595539168286430452988996558345632804),(387951929,471281825491833535018790507913306088211395136543598500754130051462796),(387951228,(-67325997759521170576491400596648123023732162443479619069440848647800)),(387951201,134652313169795690071015574932900551989571010328765468956954608229802),(387951200,67325838934331834598264043929036430058119933775957931219431248645798),(387933003,67325521285826535959296379267509042956889428290955683550275115772200),(387932976,201977516804119527608509086717567721736237760381268822023322099713598),(387932975,134650883747587759754082356797864824510044586967784707615568985318602),(387932274,(-67325521285826535959296379267509042956889428290955683550275115772200)),(387932247,134651360220158370557560423196545473015009362066913614769706364417998),(387932246,67325362461761223794785977530355781553155158676829024065293869546402),(387439471,201976722681919594352346400726901254568164520743742638835000233964400),(387439470,336630465271675164461230084716760615196385774476684885984423687044798),(387439444,403953921837533823321887822782941589203171775640009213189166200804400),(387439443,28541577563656365252164052564598813083773708982699466162547233762931658000),(387439442,403953921837533823321887822782941589203171775640009213189166200804400),(387420517,1009889807575496409694341814501040285207818357509426641790608361751200),(387420516,1683162650047762766505533325499448182899742007164123735855469107326004),(387420490,1413849923592417007094485735154706831778875957813210192546790218391200),(387420489,57085982891484536283881005585892079259146269137578365594204790097202648400),(387420488,1413849923592417007094485735154706831778875957813210192546790218391200),(387419788,(-201978152104127524669279618861936982047690944104723400176385856875600)),(387419787,(-336632847660380832484946658589594389033411243166844858195364985083002)),(387419761,201978152104127524669279618861936982047690944104723400176385856875600),(387419760,28541038959644951413099857158710050367208458097993346567465105025868356202),(387419759,201978152104127524669279618861936982047690944104723400176385856875600),(387401563,201976722681919594352346400726901254568164520743742638835000233964400),(387401562,336630465271675164461230084716760615196385774476684885984423687044798),(387401536,403953921837533823321887822782941589203171775640009213189166200804400),(387401535,28541577563656365252164052564598813083773708982699466162547233762931658000),(387401534,403953921837533823321887822782941589203171775640009213189166200804400),(387400834,(-201976722681919594352346400726901254568164520743742638835000233964400)),(387400833,(-336630465271675164461230084716760615196385774476684885984423687044798)),(387400807,201976722681919594352346400726901254568164520743742638835000233964400),(387400806,28540836971486819892244560023015163047307880547612205091889572993741251598),(387400805,201976722681919594352346400726901254568164520743742638835000233964400),(386908030,67325362461761223794785977530355781553155158676829024065293869546402),(386908029,67325521285826535959296379267509042956889428290955683550275115772200),(386908003,134650883747587759754082356797864824510044586967784707615568985318602),(386908002,201977516804119527608509086717567721736237760381268822023322099713598),(386889076,336628877024277898166069509914113194751247122448182436793028464131596),(386889075,336629671149475231205067398726094148028312534839158702796101821295600),(386889049,471281825491833535018790507913306088211395136543598500754130051462796),(386889048,605938426951108240870627828515306595539168286430452988996558345632804),(386888347,(-67325838934331834598264043929036430058119933775957931219431248645798)),(386888346,(-67325997759521170576491400596648123023732162443479619069440848647800)),(386888320,67325838934331834598264043929036430058119933775957931219431248645798),(386888319,134652313169795690071015574932900551989571010328765468956954608229802),(386870122,67325362461761223794785977530355781553155158676829024065293869546402),(386870121,67325521285826535959296379267509042956889428290955683550275115772200),(386870095,134650883747587759754082356797864824510044586967784707615568985318602),(386870094,201977516804119527608509086717567721736237760381268822023322099713598),(386869393,(-67325362461761223794785977530355781553155158676829024065293869546402)),(386869392,(-67325521285826535959296379267509042956889428290955683550275115772200)),(386869366,67325362461761223794785977530355781553155158676829024065293869546402),(386869365,134651360220158370557560423196545473015009362066913614769706364417998),(373090564,134651201396093058393050021459392211611275092452786955284725118192200),(373090563,(-67326315408026469215459065258175510124962667928481866738596981521398)),(373090537,269302085143680818147132378257257036121319679420571662900294103510802),(373090536,28540163708173900200557294144404713264761372642444531214080560725108745798),(373071610,673260136426021178489274415774946137179505822670267938994506540455600),(373071609,(-336633641784828816020174453658337775042360662761175024532603628892804)),(373071583,942564762762240484538523501632211890755893704317599865394470625078396),(373071582,57081943260147208674576476425768077089183623897682933313001225121303604004),(373070881,(-269303991038459359267543662790973412105810877880681331395817105521398)),(373070880,28539827081043950007970131657694592966703584199577123281119509137367807800),(373070854,134651836693853005174755444525684553081852096219437550288872097293598),(373070853,28540029059196054135494800937313454903685631890521228004519685523224683400),(373052656,134651201396093058393050021459392211611275092452786955284725118192200),(373052655,(-67326315408026469215459065258175510124962667928481866738596981521398)),(373052629,269302085143680818147132378257257036121319679420571662900294103510802),(373052628,28540163708173900200557294144404713264761372642444531214080560725108745798),(373051927,(-269302085143680818147132378257257036121319679420571662900294103510802)),(373051926,28539625101462420300433097762940598741971674934883463310491260466920612200),(373051900,134650883747587759754082356797864824510044586967784707615568985318602),(373051899,28539827078185102220027450109341325643226243099404207053130095467154576600),(372559123,(-134650883747587759754082356797864824510044586967784707615568985318602)),(372559122,(-67325521285826535959296379267509042956889428290955683550275115772200)),(372559096,(-134650883747587759754082356797864824510044586967784707615568985318602)),(372559095,28539557775147012273963882303875340566461549972215534828624521869939090802),(372540169,(-673258548173753129371136908640207342779559657287341139589130285427196)),(372540168,(-336629671149475231205067398726094148028312534839158702796101821295600)),(372540142,(-471281825491833535018790507913306088211395136543598500754130051462796)),(372540141,57080327420159596702352969575359499749647499068751187112976357340320758396),(372539440,28539557776099958539209302976963068386190121779724786481467195173051065798),(372539439,28539490450261024207374704712919139349760063659791010523535975741802420000),(372539413,(-67325838934331834598264043929036430058119933775957931219431248645798)),(372539412,28539557776099958539209302976963068386190121779724786481467195173051065798),(372521215,(-134650883747587759754082356797864824510044586967784707615568985318602)),(372521214,(-67325521285826535959296379267509042956889428290955683550275115772200)),(372521188,(-134650883747587759754082356797864824510044586967784707615568985318602)),(372521187,28539557775147012273963882303875340566461549972215534828624521869939090802),(372520486,28539355798424330354369529957474613665206981807694791085985686869705126402),(372520485,28539288473061868593145735171497083309425428652536114256961621575835580000),(372520459,(-67325362461761223794785977530355781553155158676829024065293869546402)),(372520458,28539355798424330354369529957474613665206981807694791085985686869705126402),(14900031,28539423124263264686204128221518542701637039927628567043916906300953772200),(14900030,(-67325521285826535959296379267509042956889428290955683550275115772200)),(14900004,28539288473061868593145735171497083309425428652536114256961621575835580000),(14900003,28539288473061868593145735171497083309425428652536114256961621575835580000),(14899302,28539894406088756519739147012026456007725251322765110642417660431005234996),(14899301,(-134652154342358303813723109187211940183082601704439797958028230167196)),(14899275,134651201396093058393050021459392211611275092452786955284725118192200),(14899274,134651201396093058393050021459392211611275092452786955284725118192200),(14881077,28539625102415368813728797501137404638619087618572671767317082686810647800),(14881076,(-67325997759521170576491400596648123023732162443479619069440848647800)),(14881050,28539490450261024207374704712919139349760063659791010523535975741802420000),(14881049,28539490450261024207374704712919139349760063659791010523535975741802420000),(14880348,85621635689989773829766126714766148061029777542871335996617035071403493408),(14880347,(-605940332852630938131503094054810344308460950095028135736925446889008)),(14880321,28540365688073080661443246071932447093799224013823632990939627468466875600),(14880320,28540365688073080661443246071932447093799224013823632990939627468466875600),(14879619,28539625102415368813728797501137404638619087618572671767317082686810647800),(14879618,(-67325997759521170576491400596648123023732162443479619069440848647800)),(14861394,28539894406088756519739147012026456007725251322765110642417660431005234996),(14861393,(-134652154342358303813723109187211940183082601704439797958028230167196)),(14861367,134651201396093058393050021459392211611275092452786955284725118192200),(14861366,134651201396093058393050021459392211611275092452786955284725118192200),(14860665,28539423124263264686204128221518542701637039927628567043916906300953772200),(14860664,(-67325521285826535959296379267509042956889428290955683550275115772200)),(14368590,28539894405135810254493726338938728187996679515255858989574987127893260000),(14368589,134651201396093058393050021459392211611275092452786955284725118192200),(14368563,28539625101462420300433097762940598741971674934883463310491260466920612200),(14368562,(-134651201396093058393050021459392211611275092452786955284725118192200)),(14367861,28540500345627481330611695605408444822661168786969417073920329218840905402),(14367860,269304626336219306049249085857265753576387881647331926399964084622796),(14367834,134652789642366300874493641331581200494535785427894376111091987329198),(14367833,(-635297759946781705423066292341470577003766650595004146979101398)),(14349636,28540096386623245980849792326302193526458753991851711259323316859192740000),(14349635,134652154344606354092788218265288859023958781661243781106945008227800),(14349609,28539827081043950007970131657694592966703584199577123281119509137367807800),(14349608,(-134652154344606354092788218265288859023958781661243781106945008227800)),(14348907,85623857498899026545051128439064025306136420485395598256329400760927505796),(14348906,1211882095150325093281536855799551674088329731916363941527650824717808),(14348880,28540702329179666249599250282338329415648260822147996821689169193717405004),(14348879,(-134656283803650574110827614530304827430858951090623907210374351120604)),(14348178,28540096386623245980849792326302193526458753991851711259323316859192740000),(14348177,134652154344606354092788218265288859023958781661243781106945008227800),(14329953,28540500345627481330611695605408444822661168786969417073920329218840905402),(14329952,269304626336219306049249085857265753576387881647331926399964084622796),(14329926,134652789642366300874493641331581200494535785427894376111091987329198),(14329925,(-635297759946781705423066292341470577003766650595004146979101398)),(14329224,28539894405135810254493726338938728187996679515255858989574987127893260000),(14329223,134651201396093058393050021459392211611275092452786955284725118192200),(551124,28539827080090998122592384237580789818033789468561720557826956018510363400),(551123,134651360220158370557560423196545473015009362066913614769706364417998),(551097,28539423124263264686204128221518542701637039927628567043916906300953772200),(551096,28539355798424330354369529957474613665206981807694791085985686869705126402),(550422,201977199155614228969541422056040334635007254896266574354165966840000),(550395,28541173607352159245164993070470167286728454476991213519730029907995967404),(550394,673259342295953062627299594630873809947632896924867322777452151176394),(550368,201977199155614228969541422056040334635007254896266574354165966840000),(550367,201976722681919594352346400726901254568164520743742638835000233964400),(532170,28540029061101963526395880711839923269438179149749614570106497483044376600),(532169,134652313169795690071015574932900551989571010328765468956954608229802),(532143,28539625102415368813728797501137404638619087618572671767317082686810647800),(532142,28539557776099958539209302976963068386190121779724786481467195173051065798),(531468,28540836973233908589915522969056891511821406119897171797283630871282127800),(531441,114166444977457508320118460398606145048925756349817147038207629251461054992),(531440,28542654794550137843315258043453272365499424614661307210847223218063697014),(531414,28540836973233908589915522969056891511821406119897171797283630871282127800),(531413,28540769644059638163143666598396431363457377289026400631509162167269692598),(530739,28539625102415368813728797501137404638619087618572671767317082686810647800),(530712,28540029061101963526395880711839923269438179149749614570106497483044376600),(530711,134652313169795690071015574932900551989571010328765468956954608229802),(512514,201977199155614228969541422056040334635007254896266574354165966840000),(512487,28541173607352159245164993070470167286728454476991213519730029907995967404),(512486,673259342295953062627299594630873809947632896924867322777452151176394),(512460,201977199155614228969541422056040334635007254896266574354165966840000),(512459,201976722681919594352346400726901254568164520743742638835000233964400),(511785,28539423124263264686204128221518542701637039927628567043916906300953772200),(511758,28539827080090998122592384237580789818033789468561720557826956018510363400),(511757,134651360220158370557560423196545473015009362066913614769706364417998),(19684,269304149863648695245771019458585105071423106548203019245826705523400),(19683,85622174302895435739396945264151387323231957067590465294910967409501517204),(19682,269304149863648695245771019458585105071423106548203019245826705523400),(19656,57080058117121506756289401769893514672882805941562514888470783743105272598),(19655,28539827078185102220027450109341325643226243099404207053130095467154576600),(18982,336629988797980529844035063387621535129543040324160950465257954169198),(18981,605939062248868187652333251581598937009745290197103584000705324734202),(18955,1211874947986830774024787243299697633014391872066521012602147485681002),(18954,114168734107281980737732909966414845623546249480585634149117523919569098404),(18953,1211874947986830774024787243299697633014391872066521012602147485681002),(18927,605939062248868187652333251581598937009745290197103584000705324734202),(18926,336629988797980529844035063387621535129543040324160950465257954169198),(730,269306055773039596325545545926950857618682334934768606057786525216600),(729,85622780264987575356430600394707214516396802011289811323141274252631707196),(728,269306055773039596325545545926950857618682334934768606057786525216600),(702,57080462082002306708402905605702124703092950766393527045795199367002435202),(701,28540029059196054135494800937313454903685631890521228004519685523224683400),(28,28541914200951154539081675488454622185497992007161705308481539598078920604),(27,57083895761730095827776675297530487669852078168962815006529137575600675598),(1,28545280567069623841043468944516488280705514627505477299625115634550758996),(0,199800603724874686350889537207770175171932984437722174826336000150210996093)]
def codeData:List (List ℤ):=[[0,(-19683),0,0,0,0,0,0,0,0,0,0,0],[19683,0,729,0,0,0,0,0,0,0,0,0,0],[0,(-729),0,(-729),0,0,0,0,0,0,0,0,0],[0,0,729,0,0,387420489,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,(-27),0,0,0,0,0],[0,0,0,(-387420489),0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,27,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,(-14348907),0,0,(-14348907)],[0,0,0,0,0,0,0,0,14348907,0,1,0,0],[0,0,0,0,0,0,0,0,0,(-1),0,(-1),0],[0,0,0,0,0,0,0,0,0,0,1,0,531441],[0,0,0,0,0,0,0,0,14348907,0,0,(-531441),0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2]),8191),((1,[0,1,2,3]),8191),((2,[0,1,2,3,4]),8191),((3,[1,2,3,4,5,6]),8190),((4,[2,3,4,6,7]),8188),((5,[3,5,6,8]),8184),((6,[3,4,5,6,7,8,9]),8184),((7,[4,6,7,9,10]),8176),((8,[5,6,8,9,12]),8160),((9,[6,7,8,9,10,11,12]),8128),((10,[7,9,10,11]),8064),((11,[9,10,11,12]),7936),((12,[8,9,11,12]),6912)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 13 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 13 opts):=by decide +kernel
theorem hreq:(8191:ℕ)=HuckelBitEnum70.mask (List.finRange 13):=by decide +kernel
def rad:ℕ:=7^13*(1+3)^13
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=13:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 14 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187)],[(3,8188),(5,8186),(6,8185),(9,8182),(10,8181),(12,8179)],[(7,8184),(11,8180),(13,8178),(14,8177),(19,8172),(21,8170),(22,8169),(25,8166),(26,8165),(28,8163)],[(15,8176),(23,8168),(27,8164),(29,8162),(39,8152),(43,8148),(45,8146),(51,8140),(53,8138),(57,8134),(71,8120),(75,8116),(77,8114),(83,8108),(85,8106),(89,8102)],[(31,8160),(47,8144),(55,8136),(59,8132),(79,8112),(87,8104),(91,8100),(103,8088),(107,8084),(115,8076),(143,8048),(151,8040),(155,8036),(167,8024),(171,8020),(179,8012),(199,7992),(203,7988),(211,7980)],[(63,8128),(95,8096),(111,8080),(119,8072),(159,8032),(175,8016),(183,8008),(207,7984),(215,7976),(231,7960),(287,7904),(303,7888),(311,7880),(335,7856),(343,7848),(359,7832),(399,7792),(407,7784),(423,7768),(455,7736)],[(127,8064),(191,8000),(223,7968),(239,7952),(247,7944),(319,7872),(351,7840),(367,7824),(375,7816),(415,7776),(431,7760),(439,7752),(463,7728),(471,7720),(487,7704),(575,7616),(607,7584),(623,7568),(631,7560),(671,7520),(687,7504),(695,7496),(719,7472),(727,7464),(743,7448),(799,7392),(815,7376),(823,7368),(847,7344),(855,7336),(871,7320),(911,7280),(919,7272),(935,7256),(967,7224)],[(255,7936),(383,7808),(447,7744),(479,7712),(495,7696),(639,7552),(703,7488),(735,7456),(751,7440),(831,7360),(863,7328),(879,7312),(927,7264),(943,7248),(975,7216),(1151,7040),(1215,6976),(1247,6944),(1263,6928),(1343,6848),(1375,6816),(1391,6800),(1439,6752),(1455,6736),(1487,6704),(1599,6592),(1631,6560),(1647,6544),(1695,6496),(1711,6480),(1743,6448),(1823,6368),(1839,6352),(1871,6320),(1935,6256)],[(511,7680),(767,7424),(895,7296),(959,7232),(991,7200),(1279,6912),(1407,6784),(1471,6720),(1503,6688),(1663,6528),(1727,6464),(1759,6432),(1855,6336),(1887,6304),(1951,6240),(4351,3840),(4479,3712),(4543,3648),(4575,3616),(4735,3456),(4799,3392),(4831,3360),(4927,3264),(4959,3232),(5023,3168),(5247,2944),(5311,2880),(5343,2848),(5439,2752),(5471,2720),(5535,2656),(5695,2496),(5727,2464),(5791,2400),(5919,2272)],[(1023,7168),(1535,6656),(1791,6400),(1919,6272),(1983,6208),(2559,5632),(2815,5376),(2943,5248),(3007,5184),(3327,4864),(3455,4736),(3519,4672),(3711,4480),(3775,4416),(3903,4288),(4607,3584),(4863,3328),(4991,3200),(5055,3136),(5375,2816),(5503,2688),(5567,2624),(5759,2432),(5823,2368),(5951,2240),(6399,1792),(6527,1664),(6591,1600),(6783,1408),(6847,1344),(6975,1216),(7295,896),(7359,832),(7487,704),(7743,448)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(3967,4224),(5119,3072),(5631,2560),(5887,2304),(6015,2176),(6655,1536),(6911,1280),(7039,1152),(7423,768),(7551,640),(7807,384)],[(4095,4096),(6143,2048),(7167,1024),(7679,512),(7935,256)],[(8191,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:SevenGram.compute (HuckelWidePack74.base rad:ℤ) d code preRows 8191 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 8191).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 8191 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (SevenGram.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 8191 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 14):(SevenLoss.balance (select k.val expectedTable) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 26→Fin 26→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 26) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 26) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤13
  · exact SevenLoss.certified A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end SevenPatch4
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch13
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0)}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),((-1),3,false),((-1),3,true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(0,3,true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true),(2,(-1),false),(2,(-1),true),(2,0,true)]
def lidx:Fin 14→Fin 26:=![2,4,6,8,10,12,14,16,17,19,21,22,24,25]
def ridx:Fin 12→Fin 26:=![7,15,5,13,3,0,1,11,9,18,23,20]
def lsite (i:Fin 14):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 12):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 12)):=[[5,6],[4,6],[2,4],[0,2],[5,8],[6,7,8],[3,4,7],[1,2,3],[0,1],[8,9],[7,9,11],[3,11],[9,10],[10,11]]
def E (i:Fin 14) (j:Fin 12):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 14) (j:Fin 12):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 12)):=[[0,1,2],[0,1,2,3],[0,1,2,3,4],[1,2,3,4,7,11],[2,3,4,6,7],[5,6,8],[4,5,6,7,8],[3,4,6,7,8,9,11],[5,6,7,8,9],[7,8,9,10,11],[9,10,11],[3,7,9,10,11]]
def opts (i:Fin 12):List (Fin 12):=go[i.val]?.getD []
def A (i j:Fin 12):Prop:=i≠j∧j∈opts i
instance (i j:Fin 12):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 14)):=[[0,8,3,0,0,0,0,0,0,0,0,0],[8,0,7,7,0,0,0,0,0,0,0,0],[3,7,0,7,2,0,0,0,0,0,0,0],[0,7,7,0,6,0,0,6,0,0,0,11],[0,0,2,6,0,0,1,6,0,0,0,0],[0,0,0,0,0,0,0,0,4,0,0,0],[0,0,0,0,1,0,0,5,5,0,0,0],[0,0,0,6,6,0,5,0,5,10,0,10],[0,0,0,0,0,4,5,5,0,9,0,0],[0,0,0,0,0,0,0,10,9,0,12,10],[0,0,0,0,0,0,0,0,0,12,0,13],[0,0,0,11,0,0,0,10,0,10,13,0]]
def via (i j:Fin 12):Fin 14:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 12):ℕ:=([2,2,3,3,3,2,3,3,3,3,2,3]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,10),(3,14),(5,16),(7,17),(18,21),(20,22),(23,25)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,1),(1,2),(2,0)],[(12,1)],[(12,1),(1,2)],[(12,1),(1,4),(4,3)],[(12,1),(1,4)],[(12,1),(1,4),(4,3),(3,6),(6,5)],[(12,1),(1,4),(4,3),(3,6)],[(12,1),(1,4),(4,3),(3,6),(6,5),(5,8),(8,7)],[(12,1),(1,4),(4,3),(3,6),(6,5),(5,8)],[(12,9)],[(12,9),(9,10)],[(12,11)],[],[(12,11),(11,14),(14,13)],[(12,11),(11,14)],[(12,11),(11,14),(14,13),(13,16),(16,15)],[(12,11),(11,14),(14,13),(13,16)],[(12,11),(11,14),(14,13),(13,16),(16,15),(15,17)],[(12,9),(9,19),(19,18)],[(12,9),(9,19)],[(12,11),(11,21),(21,20)],[(12,11),(11,21)],[(12,11),(11,14),(14,13),(13,22)],[(12,9),(9,19),(19,18),(18,24),(24,23)],[(12,9),(9,19),(19,18),(18,24)],[(12,11),(11,21),(21,20),(20,25)]]
def paths (i:Fin 26):List (Fin 26×Fin 26):=pathList[i.val]?.getD []
def w (i j:Fin 12):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 12,(Finset.univ.filter (fun x:Fin 14=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(253906250,10156250,243750000,2),(10156225,390625,9765600,2),(9765000,(-625),9765625,2),(390601,(-25),390626,2)],[(253906250,10156250,243750000,26),(10156225,390625,9765600,22),(9765000,(-625),9765625,22),(390601,(-25),390626,26)],[(253906251,10156251,243750000,2),(253906250,10156250,243750000,128),(253906226,10156251,243749975,2),(253905650,10156250,243749400,2),(253905625,10155650,243749975,2),(253515000,9765600,243749400,2),(244140601,(-9765624),253906225,2),(10156225,390625,9765600,90),(10155626,390025,9765601,2),(9765001,(-391225),10156226,2),(9765000,(-625),9765625,92),(9750000,(-15625),9765625,2),(390601,(-25),390626,126),(390001,(-625),390626,2)],[(253921250,9780625,244140625,2),(253906251,9765626,244140625,18),(253906250,9765625,244140625,298),(253906226,9765601,244140625,18),(253905650,9765025,244140625,14),(253905625,390600,253515025,14),(253891250,9750625,244140625,2),(253515000,9765600,243749400,14),(244140601,390626,243749975,18),(10171225,405625,9765600,2),(10156225,390625,9765600,170),(10155626,390025,9765601,14),(10141225,375625,9765600,2),(9765001,(-625),9765626,14),(9765000,(-625),9765625,182),(9750000,(-15600),9765600,16),(405601,14975,390626,2),(390601,(-25),390626,284),(390001,(-625),390626,14),(375601,(-15025),390626,2)],[(253921250,9780625,244140625,12),(253906251,9765626,244140625,52),(253906250,9765625,244140625,332),(253906226,9765600,244140626,54),(253905651,9765025,244140626,2),(253905650,10156250,243749400,32),(253905625,390600,253515025,34),(253891250,9750625,244140625,12),(253890650,10141250,243749400,2),(253890625,375600,253515025,2),(253515001,9765025,243749976,2),(253515000,(-625),253515625,32),(253500000,(-625),253500625,2),(244140601,(-24),244140625,50),(244140001,(-625),244140626,2),(10171225,390600,9780625,8),(10156225,390600,9765625,144),(10155626,390025,9765601,34),(10141225,390600,9750625,8),(10140626,(-15600),10156226,2),(9765001,(-625),9765626,32),(9765000,(-625),9765625,172),(9750001,(-625),9750626,2),(9750000,(-625),9750625,42),(405601,(-24),405625,10),(390601,(-25),390626,300),(390001,(-599),390600,32),(375601,(-15025),390626,10),(375001,(-599),375600,2)],[(253921251,406226,253515025,2),(253921250,10171250,243750000,20),(253921226,10171251,243749975,2),(253906251,390626,253515625,54),(253906250,9765625,244140625,156),(253906226,9765600,244140626,62),(253905651,9765025,244140626,6),(253905650,9765025,244140625,26),(253905625,9765025,244140600,32),(253891251,10156226,243735025,2),(253891250,(-14975),253906225,20),(253891226,1,253891225,2),(253890650,10140650,243750000,8),(253890625,9750600,244140025,8),(253515001,(-390625),253905626,6),(253515000,9765025,243749975,26),(253500000,(-15600),253515600,8),(244155601,406226,243749375,2),(244140601,390600,243750001,48),(244140001,390626,243749375,6),(244125601,(-25),244125626,2),(10171225,14999,10156226,8),(10156225,390625,9765600,40),(10155626,(-625),10156251,32),(10141225,(-243765000),253906225,8),(10140626,(-15024),10155650,8),(9765001,(-624),9765625,26),(9765000,(-15625),9780625,7),(9765000,(-600),9765600,63),(9750001,(-406225),10156226,8),(9750000,(-25),9750025,40),(405601,(-24),405625,12),(390601,(-25),390626,130),(390001,(-624),390625,22),(390001,(-24),390025,4),(375601,(-9780625),10156226,12),(375001,1,375000,8)],[(253921251,9780626,244140625,1),(253921251,9765626,244155625,3),(253921250,9765625,244155625,8),(253921226,9780600,244140626,1),(253921226,405626,253515600,3),(253906251,390626,253515625,14),(253906250,390625,253515625,22),(253906226,9765600,244140626,20),(253905651,9780626,244125025,1),(253905651,375026,253530625,1),(253905650,9765025,244140625,6),(253905625,390600,253515025,8),(253891251,9765625,244125626,4),(253891250,9750625,244140625,8),(253891226,375625,253515601,4),(253890651,10155650,243735001,2),(253890650,10155650,243735000,4),(253890650,390625,253500025,2),(253890625,(-15600),253906225,8),(253515001,(-24),253515025,2),(253515000,14975,253500025,6),(253500001,(-24),253500025,2),(253500000,(-15624),253515624,6),(244155601,14976,244140625,2),(244140601,(-24),244140625,12),(244140001,15001,244125000,2),(244125601,(-14999),244140600,2),(244125001,(-24),244125025,2),(10155626,(-625),10156251,8),(10140626,375025,9765601,8),(9765001,(-624),9765625,6),(9765000,(-625),9765625,10),(9750001,(-15625),9765626,6),(9750000,(-25),9750025,10),(405601,14975,390626,2),(390601,(-25),390626,16),(390001,(-15624),405625,4),(390001,(-24),390025,2),(375601,(-15024),390625,2),(375001,(-14999),390000,6)]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 13):∀ a∈as k.val,SevenLoss.splitOK 12 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 210239 13 [(253921251,(-122177781796270906221650757182406508579716203386101683196452011749122)),(253921250,(-244356725865610748533091346484178938870948290715278123760222489224958)),(253921226,(-122177781796270906221650757182406508579716203386101683196452011749122)),(253921225,122178072364365380073867447316175810748215889972598003111794267728640),(253906251,(-427625650466981905931645104074950466838747618538223800567664087605756)),(253906250,(-671988333017745994664923940192721673987813539166623846801562290969604)),(253906226,(-610892686371419977596992885604873069912866518288692110972018565642236)),(253906225,610894139220875887214304563460094388630495491118532099870657907960320),(253905651,(-61089254108167165443697024347516094494402696364366627207902466287358)),(253905650,(-183268343464491169013197305738944210593282817052863559270807644613120)),(253905626,183267907609412533902920923515519222617135097107046747856330687783676),(253905625,(-244357597572658334456894330086460305087685513417230186478710110900478)),(253891251,(-122177781796270906221650757182406508579716203386101683196452011749122)),(253891250,(-244356725865610748533091346484178938870948290715278123760222489224958)),(253891226,(-122177781796270906221650757182406508579716203386101683196452011749122)),(253891225,122178072364365380073867447316175810748215889972598003111794267728640),(253890651,(-61088818256198214630170422968659716253813193608231375903891801441282)),(253890650,(-183267035904438071665347781529922603074118899750468310404354478036480)),(253890626,183266600052469120851821180151066224833529396994333059100343813190404),(253890625,(-244355854160636286295518204498582319327932093358699686308246279477762)),(253530626,122177781796270906221650757182406508579716203386101683196452011749122),(253530625,916338230493228940760254655057711725037628002612201610636132856308476),(253530624,122177781796270906221650757182406508579716203386101683196452011749122),(253530601,61088818256198214630170422968659716253813193608231375903891801441282),(253530600,183267035904438071665347781529922603074118899750468310404354478036480),(253515626,427625650466981905931645104074950466838747618538223800567664087605756),(253515625,2749041278635337597667247383494888709316366915484476625018349615375368),(253515624,427625650466981905931645104074950466838747618538223800567664087605756),(253515601,305445979973777913976788370831695033365350987079644750968124955512316),(253515600,916340845618517950834509078233272425178011022327579459874551518090240),(253515026,61089254108167165443697024347516094494402696364366627207902466287358),(253515025,610895156212834510709937397535346693981159721834431028821768818557442),(253515024,61089254108167165443697024347516094494402696364366627207902466287358),(253515001,(-61089254108167165443697024347516094494402696364366627207902466287358)),(253515000,(-183268343464491169013197305738944210593282817052863559270807644613120)),(253500626,122177781796270906221650757182406508579716203386101683196452011749122),(253500625,916338230493228940760254655057711725037628002612201610636132856308476),(253500624,122177781796270906221650757182406508579716203386101683196452011749122),(253500601,61088818256198214630170422968659716253813193608231375903891801441282),(253500600,183267035904438071665347781529922603074118899750468310404354478036480),(253500026,61088818256198214630170422968659716253813193608231375903891801441282),(253500025,610890797674486891863786909544024145019186090216214744568931445297918),(253500024,61088818256198214630170422968659716253813193608231375903891801441282),(253500001,(-61088818256198214630170422968659716253813193608231375903891801441282)),(253500000,(-183267035904438071665347781529922603074118899750468310404354478036480)),(244156226,61088818256198214630170422968659716253813193608231375903891801441282),(244156225,183267035904438071665347781529922603074118899750468310404354478036480),(244155626,305444817700708977886998538712329111653835103136569993600806489785602),(244155625,671981504627618192227163308573532786166679711896923486875910367083518),(244155601,(-61088963540072691591480334213746792325903009777870307292560210307840)),(244155600,122178072364365380073867447316175810748215889972598003111794267728640),(244141226,61089254108167165443697024347516094494402696364366627207902466287358),(244141225,183268343464491169013197305738944210593282817052863559270807644613120),(244140626,1282878985389354739483833283548584783282109364559967133404776970831354),(244140625,2504682809351485424983704597437430436521772827755772714738196086044166),(244140601,(-366536396358814740487948079727434372344344922173857173359761621318398)),(244140600,733073664429168841597331446230378882969965114563164283237573751132158),(244140026,61089254108167165443697024347516094494402696364366627207902466287358),(244140025,183268343464491169013197305738944210593282817052863559270807644613120),(244140001,(-61089254108167165443697024347516094494402696364366627207902466287358)),(244140000,122178653501245368459223899168003128122732400742680120648428221496318),(244125626,305444817700708977886998538712329111653835103136569993600806489785602),(244125625,671981504627618192227163308573532786166679711896923486875910367083518),(244125601,(-61088963540072691591480334213746792325903009777870307292560210307840)),(244125600,122178072364365380073867447316175810748215889972598003111794267728640),(244125026,61088818256198214630170422968659716253813193608231375903891801441282),(244125025,183267035904438071665347781529922603074118899750468310404354478036480),(244125001,(-61088818256198214630170422968659716253813193608231375903891801441282)),(244125000,122177781796270906221650757182406508579716203386101683196452011749122),(243765625,183267035904438071665347781529922603074118899750468310404354478036480),(243765624,61088818256198214630170422968659716253813193608231375903891801441282),(243765601,145283874476961309911245087076072089816169638931388668408866558),(243765600,244358178710574883452770721166171485524039216031620238859298944723200),(243765599,145283874476961309911245087076072089816169638931388668408866558),(243765025,183267471757443583089394322136662844376545594350911496552320022937600),(243765024,61088963540072691591480334213746792325903009777870307292560210307840),(243765001,122178798785465365350130678056685354219142271159537509175102068609278),(243765000,1771598248526001354556928990435081475270251753000285788671786703127042),(243764999,122178798785465365350130678056685354219142271159537509175102068609278),(243764976,61088963540072691591480334213746792325903009777870307292560210307840),(243764975,183267471757443583089394322136662844376545594350911496552320022937600),(243750625,183268343464491169013197305738944210593282817052863559270807644613120),(243750624,61089254108167165443697024347516094494402696364366627207902466287358),(243750601,145284911037571829850472970939133927008013946866232623288921602),(243750600,244359922139181958081887792436843534238552005150791183202294282540800),(243750599,145284911037571829850472970939133927008013946866232623288921602),(243750025,1099612675924674803248719520058650533307397240402452398502773211998720),(243750024,366536396358814740487948079727434372344344922173857173359761621318398),(243750001,488719989557746600349358937627006235459068769627258161330317533176326),(243750000,6170119415831547443998698659212799387909198037500969670627001151466236),(243749999,488719989557746600349358937627006235459068769627258161330317533176326),(243749976,366536396358814740487948079727434372344344922173857173359761621318398),(243749975,1099612675924674803248719520058650533307397240402452398502773211998720),(243749401,145284911037571829850472970939133927008013946866232623288921602),(243749400,244359922139181958081887792436843534238552005150791183202294282540800),(243749399,145284911037571829850472970939133927008013946866232623288921602),(243749376,61089254108167165443697024347516094494402696364366627207902466287358),(243749375,183268343464491169013197305738944210593282817052863559270807644613120),(243735025,183267471757443583089394322136662844376545594350911496552320022937600),(243735024,61088963540072691591480334213746792325903009777870307292560210307840),(243735001,122178798785465365350130678056685354219142271159537509175102068609278),(243735000,1771598248526001354556928990435081475270251753000285788671786703127042),(243734999,122178798785465365350130678056685354219142271159537509175102068609278),(243734976,61088963540072691591480334213746792325903009777870307292560210307840),(243734975,183267471757443583089394322136662844376545594350911496552320022937600),(243734401,145283874476961309911245087076072089816169638931388668408866558),(243734400,244358178710574883452770721166171485524039216031620238859298944723200),(243734399,145283874476961309911245087076072089816169638931388668408866558),(243734376,61088818256198214630170422968659716253813193608231375903891801441282),(243734375,183267035904438071665347781529922603074118899750468310404354478036480),(10171251,244355854160636286295518204498582319327932093358699686308246279477762),(10171250,488714032870174609137768986436869941790134117546011990323590344145918),(10171226,122178072364365380073867447316175810748215889972598003111794267728640),(10171225,(-581136879988385356451851827317374516510770082117536633953767678)),(10156251,855252317930414210056555345398382011092697515305844403886001972628476),(10156250,1343978264185061926820173592071259269155219847088736473361083484910084),(10156226,610894139220875887214304563460094388630495491118532099870657907960320),(10156225,(-2905702367044004254222678062554770769868083803013287728620636164)),(10155651,122178653501245368459223899168003128122732400742680120648428221496318),(10155650,366537122785097541142766685225461400917326488471384030928581750827520),(10155626,(-244357597572658334456894330086460305087685513417230186478710110900478)),(10155625,244358178713684575145096254307004223952373375796833965098299861423360),(10141251,244355854160636286295518204498582319327932093358699686308246279477762),(10141250,488714032870174609137768986436869941790134117546011990323590344145918),(10141226,122178072364365380073867447316175810748215889972598003111794267728640),(10141225,(-581136879988385356451851827317374516510770082117536633953767678)),(10140651,122177781796270906221650757182406508579716203386101683196452011749122),(10140650,366534507661881654754742103666585447450664494101379806956674500974080),(10140626,(-244355854160636286295518204498582319327932093358699686308246279477762)),(10140625,244356435297516274680874656350409636702448604128781803844880233245440),(9780626,366534507661881654754742103666585447450664494101379806956674500974080),(9780625,1771597086245676479402353941941513321782959658601250054532444496843520),(9780624,366534507661881654754742103666585447450664494101379806956674500974080),(9780601,183267035904438071665347781529922603074118899750468310404354478036480),(9780600,305446996965736537472421204906947338716015217795543679919235866109438),(9765626,1282881019389165972261916825797594743900680057455315957773580856611840),(9765625,5192665053400676174119835165393232745520891643417106973053148630691840),(9765624,1282881019389165972261916825797594743900680057455315957773580856611840),(9765601,916340845618517950834509078233272425178011022327579459874551518090240),(9765600,1527244428382452412561718389998900506012601524137252721046950341271044),(9765026,183268343464491169013197305738944210593282817052863559270807644613120),(9765025,1221796559705522036862648729120955199589677732030235317326271056730882),(9765024,183268343464491169013197305738944210593282817052863559270807644613120),(9765001,(-183268343464491169013197305738944210593282817052863559270807644613120)),(9765000,(-305449176246312555519489125260211636978341567095317709437707244056322)),(9750626,366534507661881654754742103666585447450664494101379806956674500974080),(9750625,1771597086245676479402353941941513321782959658601250054532444496843520),(9750624,366534507661881654754742103666585447450664494101379806956674500974080),(9750601,183267035904438071665347781529922603074118899750468310404354478036480),(9750600,305446996965736537472421204906947338716015217795543679919235866109438),(9750026,183267035904438071665347781529922603074118899750468310404354478036480),(9750025,1221787842584254488306930283140219763894026240123123139793787384199678),(9750024,183267035904438071665347781529922603074118899750468310404354478036480),(9750001,(-183267035904438071665347781529922603074118899750468310404354478036480)),(9750000,(-305446996965736537472421204906947338716015217795543679919235866109438)),(406226,183267035904438071665347781529922603074118899750468310404354478036480),(406225,549802851126372823767939409405529658043947311154243366227482145587200),(405626,549803722831347286005512551391126277586963508510821803679458355334396),(405625,1160702365887920603802692926629591615777947656712635837125152635115522),(405601,(-61089689961172676867743564954256335796829390964809813355868011188478)),(405600,122179525208292954383026882770284494339469623444632183366915843171838),(391226,183268343464491169013197305738944210593282817052863559270807644613120),(391225,549806773818970889976383455346671942066027080512547895916417354956800),(390626,2382504155850240056524480698269427308399040427013092594089767864547848),(390625,4337410120315949123773998026323120532853056377907333664492602364165116),(390601,(-488719989553254825651726634453777463394530722113760287530754646356484)),(390600,977441141399964385677406906845797868237893358617352442432501734082564),(390026,183268343464491169013197305738944210593282817052863559270807644613120),(390025,549806773818970889976383455346671942066027080512547895916417354956800),(390001,(-183268343464491169013197305738944210593282817052863559270807644613120)),(390000,366537122785097541142766685225461400917326488471384030928581750827520),(375626,549803722831347286005512551391126277586963508510821803679458355334396),(375625,1160702365887920603802692926629591615777947656712635837125152635115522),(375601,(-61089689961172676867743564954256335796829390964809813355868011188478)),(375600,122179525208292954383026882770284494339469623444632183366915843171838),(375026,183267035904438071665347781529922603074118899750468310404354478036480),(375025,549802851126372823767939409405529658043947311154243366227482145587200),(375001,(-183267035904438071665347781529922603074118899750468310404354478036480)),(375000,366534507661881654754742103666585447450664494101379806956674500974080),(15625,1221787842584254488306930283140219763894026240123123139793787384199678),(15624,610890797674486891863786909544024145019186090216214744568931445297918),(15601,244358178710574883452770721166171485524039216031620238859298944723200),(15600,3054491617157828780968851874015299006434558526288082818062376241858564),(15599,244358178710574883452770721166171485524039216031620238859298944723200),(15025,549809243661421991095423658801293557888933418478126914738657112643842),(15024,305447432818742048896467745513687580018441912395986866067201411010558),(15001,1282885668499754319728319439452320217071371368926307978603317934424322),(15000,9346815256740694346480675702123128607548947699980334303482888361776644),(14999,1282885668499754319728319439452320217071371368926307978603317934424322),(14976,305447432818742048896467745513687580018441912395986866067201411010558),(14975,549809243661421991095423658801293557888933418478126914738657112643842),(625,1221796559705522036862648729120955199589677732030235317326271056730882),(624,610895156212834510709937397535346693981159721834431028821768818557442),(601,244359922139181958081887792436843534238552005150791183202294282540800),(600,3054513410118037941943126791431327430827594669210793891923960177118716),(599,244359922139181958081887792436843534238552005150791183202294282540800),(25,3970868493695154137257186436272277545931213911386871655726877573960958),(24,2138146122422503086957309985959542015335207193650045596196580796817926),(1,5681403348975036936858261543068880810026918436355035573868137511234556),(0,17197133315251023445073755871276454981223647296368725073684224513012472)]
def codeData:List (List ℤ):=[[0,(-15625),0,0,0,0,0,0,0,0,0,0],[15625,0,625,0,0,0,0,0,0,0,0,0],[0,(-625),0,(-625),0,0,0,0,0,0,0,0],[0,0,625,0,25,0,0,0,0,0,0,9765625],[0,0,0,(-25),0,0,0,(-25),0,0,0,0],[0,0,0,0,0,0,0,0,(-1),0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,25,0,0,0,0,390625,0,0],[0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,(-390625),0,0,0,(-390625)],[0,0,0,0,0,0,0,0,0,0,0,(-244140625)],[0,0,0,(-9765625),0,0,0,0,0,390625,244140625,0]]
def code (i j:Fin 12):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 12)×ℕ):=[((0,[0,1,2]),4095),((1,[0,1,2,3]),4095),((2,[0,1,2,3,4]),4095),((3,[1,2,3,4,7,11]),4094),((4,[2,3,4,6,7]),4092),((5,[5,6,8]),4088),((6,[4,5,6,7,8]),4088),((7,[3,4,6,7,8,9,11]),4088),((8,[5,6,7,8,9]),4072),((9,[7,8,9,10,11]),3976),((10,[9,10,11]),3720),((11,[3,7,9,10,11]),3720)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 12 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 12 opts):=by decide +kernel
theorem hreq:(4095:ℕ)=HuckelBitEnum70.mask (List.finRange 12):=by decide +kernel
def rad:ℕ:=7^12*(1+3)^12
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=12:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 13 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def plan:List (List HuckelGramMemo105.Key):=[[(0,4095)],[(1,4094),(2,4093),(4,4091)],[(3,4092),(5,4090),(6,4089),(9,4086),(10,4085),(12,4083)],[(7,4088),(11,4084),(13,4082),(14,4081),(19,4076),(21,4074),(22,4073),(25,4070),(26,4069),(28,4067)],[(15,4080),(23,4072),(27,4068),(29,4066),(135,3960),(139,3956),(141,3954),(147,3948),(149,3946),(153,3942),(2055,2040),(2059,2036),(2061,2034),(2067,2028),(2069,2026),(2073,2022)],[(31,4064),(79,4016),(87,4008),(91,4004),(143,3952),(151,3944),(155,3940),(199,3896),(203,3892),(211,3884),(2063,2032),(2071,2024),(2075,2020),(2119,1976),(2123,1972),(2131,1964),(2183,1912),(2187,1908),(2195,1900)],[(63,4032),(95,4000),(111,3984),(119,3976),(175,3920),(183,3912),(207,3888),(215,3880),(231,3864),(287,3808),(335,3760),(343,3752),(399,3696),(407,3688),(455,3640),(2095,2000),(2103,1992),(2127,1968),(2135,1960),(2151,1944),(2215,1880),(2247,1848),(2319,1776),(2327,1768),(2375,1720),(2439,1656)],[(127,3968),(191,3904),(223,3872),(239,3856),(247,3848),(319,3776),(351,3744),(367,3728),(375,3720),(415,3680),(431,3664),(439,3656),(463,3632),(471,3624),(487,3608),(2111,1984),(2143,1952),(2159,1936),(2167,1928),(2223,1872),(2231,1864),(2255,1840),(2263,1832),(2279,1816),(2335,1760),(2351,1744),(2359,1736),(2383,1712),(2391,1704),(2407,1688),(2447,1648),(2455,1640),(2471,1624),(2503,1592)],[(255,3840),(383,3712),(447,3648),(479,3616),(495,3600),(503,3592),(639,3456),(703,3392),(735,3360),(751,3344),(759,3336),(831,3264),(863,3232),(879,3216),(887,3208),(927,3168),(943,3152),(951,3144),(975,3120),(983,3112),(999,3096),(2175,1920),(2239,1856),(2271,1824),(2287,1808),(2295,1800),(2367,1728),(2399,1696),(2415,1680),(2423,1672),(2463,1632),(2479,1616),(2487,1608),(2511,1584),(2519,1576),(2535,1560),(2623,1472),(2655,1440),(2671,1424),(2679,1416),(2735,1360),(2743,1352),(2767,1328),(2775,1320),(2791,1304),(2847,1248),(2863,1232),(2871,1224),(2895,1200),(2903,1192),(2919,1176),(2959,1136),(2967,1128),(2983,1112),(3015,1080)],[(511,3584),(767,3328),(895,3200),(959,3136),(991,3104),(1015,3080),(2303,1792),(2431,1664),(2495,1600),(2527,1568),(2551,1544),(2687,1408),(2751,1344),(2783,1312),(2807,1288),(2879,1216),(2911,1184),(2935,1160),(2975,1120),(2999,1096),(3031,1064)],[(1023,3072),(1535,2560),(1791,2304),(1919,2176),(2039,2056),(2559,1536),(2815,1280),(2943,1152),(3063,1032),(3327,768),(3455,640),(3575,520),(3711,384),(3831,264),(3959,136)],[(2047,2048),(3071,1024),(3583,512),(3967,128),(4087,8)],[(4095,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:SevenGram.compute (HuckelWidePack74.base rad:ℤ) d code preRows 4095 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 4095).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 4095 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (SevenGram.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 4095 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 13):(SevenLoss.balance (select k.val expectedTable) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 26→Fin 26→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 26) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 26) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤12
  · exact SevenLoss.certified A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end SevenPatch13
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch23
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1),(2,(-2))}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),(0,(-2),false),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,(-3),false),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true),(2,(-3),false),(2,(-3),true),(2,(-2),true)]
def lidx:Fin 13→Fin 26:=![0,1,3,5,7,8,10,12,15,16,18,20,23]
def ridx:Fin 13→Fin 26:=![25,24,17,19,9,2,11,21,4,13,22,14,6]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[4,5],[5,6,8],[8,9,12],[11,12],[2,4],[3,4,6],[6,7,9],[9,10,11],[1,2],[0,2,3],[3,7],[7,10],[0,1]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2,3],[0,1,2],[0,1,2,3,4],[0,2,3,4,6,7],[2,3,4,5,6],[4,5,6,8],[3,4,5,6,7,8,9],[3,6,7,9,10],[5,6,8,9,12],[6,7,8,9,10,11,12],[7,9,10,11],[9,10,11,12],[8,9,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,12,9,9,0,0,0,0,0,0,0,0,0],[12,0,8,0,0,0,0,0,0,0,0,0,0],[9,8,0,9,4,0,0,0,0,0,0,0,0],[9,0,9,0,5,0,5,10,0,0,0,0,0],[0,0,4,5,0,0,5,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,1,0,0,0,0],[0,0,0,5,5,1,0,6,1,6,0,0,0],[0,0,0,10,0,0,6,0,0,6,11,0,0],[0,0,0,0,0,1,1,0,0,2,0,0,2],[0,0,0,0,0,0,6,6,2,0,7,7,2],[0,0,0,0,0,0,0,11,0,7,0,7,0],[0,0,0,0,0,0,0,0,0,7,7,0,3],[0,0,0,0,0,0,0,0,2,2,0,3,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([2,2,3,3,3,2,3,3,2,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,9),(1,11),(5,6),(16,17),(18,19),(20,21),(23,24)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,13),(13,3),(3,4),(4,1),(1,2),(2,0)],[(12,13),(13,3),(3,4),(4,1)],[(12,13),(13,3),(3,4),(4,1),(1,2)],[(12,13),(13,3)],[(12,13),(13,3),(3,4)],[(12,14),(14,5)],[(12,13),(13,3),(3,6)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7)],[(12,13),(13,10),(10,11),(11,8)],[(12,13),(13,10),(10,11),(11,8),(8,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,14)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7),(7,17),(17,15)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7),(7,17)],[(12,13),(13,10),(10,21),(21,18)],[(12,13),(13,10),(10,11),(11,8),(8,19)],[(12,22),(22,20)],[(12,13),(13,10),(10,21)],[(12,22)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16),(16,25),(25,23)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7),(7,17),(17,15),(15,24)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16),(16,25)]]
def paths (i:Fin 26):List (Fin 26×Fin 26):=pathList[i.val]?.getD []
def w (i j:Fin 13):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 13,(Finset.univ.filter (fun x:Fin 13=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(14880321,531441,14348880,2),(14348151,(-756),14348907,2),(551150,19709,531441,2),(531440,(-27),531467,2)],[(14880321,531441,14348880,24),(14348151,(-756),14348907,28),(551150,19709,531441,24),(531440,26,531414,24)],[(387951956,551124,387400832,2),(14900057,551124,14348933,2),(14900030,551124,14348906,2),(14900004,551124,14348880,2),(14880321,531441,14348880,108),(14879618,530712,14348906,2),(14348177,(-532170),14880347,2),(14348151,(-756),14348907,144),(551150,19709,531441,106),(531440,(-27),531467,108),(530711,(-14348881),14879592,2)],[(402281127,14880348,387400779,2),(401748957,14348178,387400779,2),(387951956,551124,387400832,18),(387932246,531467,387400779,2),(386869366,(-531467),387400833,2),(373052655,(-14348178),387400833,2),(372520485,(-14880348),387400833,2),(14900057,551124,14348933,14),(14900030,19682,14880348,14),(14900004,19656,14880348,12),(14880321,(-27),14880348,228),(14879618,(-1),14879619,18),(14367834,19656,14348178,2),(14348177,(-756),14348933,18),(14348151,(-756),14348907,338),(14328468,(-19710),14348178,2),(551879,20412,531467,2),(551150,19709,531441,214),(550421,19709,530712,2),(531440,(-27),531467,226),(530711,(-756),531467,16)],[(402300863,14880348,387420515,2),(402300836,14880348,387420488,2),(402300810,14879592,387421218,2),(402281127,14880348,387400779,10),(401748957,14348178,387400779,12),(387951956,19709,387932247,50),(387932246,(-1),387932247,10),(386869366,1,386869365,10),(373052655,(-14348178),387400833,12),(372520485,(-14880348),387400833,10),(14900057,19709,14880348,32),(14900030,19682,14880348,34),(14900004,19656,14880348,24),(14899328,19709,14879619,2),(14880321,(-27),14880348,226),(14879618,(-1),14879619,54),(14367860,19682,14348178,2),(14367834,19656,14348178,8),(14348177,(-1),14348178,50),(14348151,(-756),14348907,364),(14328468,(-20439),14348907,8),(551879,19709,532170,8),(551150,19709,531441,198),(550421,19709,530712,8),(531440,(-1),531441,220),(530711,(-1),530712,40)],[(402300863,531467,401769396,8),(402300836,19682,402281154,8),(402300810,14348880,387951930,6),(402281127,14348880,387932247,14),(402280424,14348204,387932220,2),(401768640,18927,401749713,2),(401748983,14328495,387420488,2),(401748957,(-756),401749713,18),(387952685,755,387951930,2),(387951956,551124,387400832,46),(387951227,550394,387400833,2),(387932246,(-1),387932247,12),(387931517,531414,387400103,2),(386870095,(-14899301),401769396,2),(386869366,(-531467),387400833,12),(373072338,(-14329198),387401536,2),(373052655,756,373051899,18),(373052629,(-18953),373071582,2),(372521188,(-14879645),387400833,2),(372520485,(-14900031),387420516,14),(14900057,26,14900031,26),(14900030,19656,14880374,32),(14900004,(-372520458),387420462,18),(14899328,18980,14880348,6),(14880321,531441,14348880,88),(14879618,530685,14348933,27),(14879618,(-730),14880348,35),(14367860,(-756),14368616,6),(14367834,18927,14348907,8),(14348177,(-730),14348907,48),(14348151,(-27),14348178,158),(14328468,(-19710),14348178,8),(551879,26,551853,8),(551150,19683,531467,76),(550421,26,550395,8),(531440,(-1),531441,86),(530711,(-756),531467,36)],[(402300863,14880374,387420489,6),(402300836,551123,401749713,8),(402300810,14899275,387401535,4),(402300134,14879645,387420489,2),(402281127,531414,401749713,4),(402280424,14348906,387931518,4),(401768666,(-756),401769422,2),(401768640,14899275,386869365,1),(401768640,14348881,387419759,1),(401748983,14348933,387400050,2),(401748957,(-27),401748984,6),(387952685,756,387951929,2),(387951956,(-14348881),402300837,10),(387951227,14879619,373071608,2),(387932246,(-27),387932273,2),(387931517,(-703),387932220,2),(386870095,(-14899301),401769396,2),(386869366,(-26),386869392,2),(373072338,(-14329197),387401535,2),(373052655,(-14348880),387401535,6),(373052629,756,373051873,2),(372521188,(-530738),373051926,4),(372520485,27,372520458,4),(14900057,755,14899302,6),(14900030,(-372520458),387420488,8),(14900004,(-27),14900031,4),(14899328,530712,14368616,2),(14880321,(-19710),14900031,8),(14879618,(-730),14880348,20),(14367860,(-387401536),401769396,2),(14367834,(-373051926),387419760,2),(14348177,(-756),14348933,12),(14348151,(-531441),14879592,20),(14328468,(-551124),14879592,2),(551879,(-386869339),387421218,1),(551879,755,551124,1),(551150,(-387400780),387951930,10),(550421,19709,530712,2),(531440,26,531414,10),(530711,(-730),531441,4),(530711,(-1),530712,6)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 212269 14 [(402300863,(-205666579608482807532051182649906854832762650861996216760874156675440)),(402300837,29105088828534263578216886655261791756023828170257814402439382332201407960),(402300836,(-274221890835483776306880273719747695146746128195423206644263751057682)),(402300810,(-137111106899706955881988544534703704246129749132984054662470433109320)),(402300134,(-68555311227000968774829091069840840313983477333426989883389594382242)),(402300108,29104608939094927060486367214519415390889446083512156724246200192354967042),(402300107,29104608939094927060486367214519415390889446083512156724246200192354967042),(402300081,29104540383783700059517592385428345550049132100034823297256316802760584800),(402281180,205666579608482807532051182649906854832762650861996216760874156675440),(402281154,29105431608320042068489272373094433686831828411295859721821088953023051078),(402281153,137111106899706955881988544534703704246129749132984054662470433109320),(402281127,(-137111752828327967105401015191754575303194345662697921758795256656158)),(402280451,68555311227000968774829091069840840313983477333426989883389594382242),(402280425,29104814605674535543293899265702065297744278846163018720462961066511642482),(402280424,(-137110783935776820424891729185043990900616379062439151981793317948362)),(402280398,29104677494890599766473474373972880253753378229783956281310979273193694120),(401769422,205666579608482807532051182649906854832762650861996216760874156675440),(401769396,274223990105784285278558379177067944068094766245762316927539982916040),(401769395,137110783935776820424891729185043990900616379062439151981793317948362),(401769369,137111106899706955881988544534703704246129749132984054662470433109320),(401768693,68555311227000968774829091069840840313983477333426989883389594382242),(401768667,137111268381481838757222091580066014518779173528569226877484562293198),(401768666,(-68555311227000968774829091069840840313983477333426989883389594382242)),(401768640,(-68555472708775851650062638115203150586632901729012162098403723566120)),(401749739,205667064055328935880230106261595415617177822996124911642184851038400),(401749713,29106322842868320304678691742897239923493684857463522045409435042107613762),(401749712,137111106899706955881988544534703704246129749132984054662470433109320),(401749687,205667064055328935880230106261595415617177822996124911642184851038400),(401749686,411335258487266124035780470757133958586873939774331543805024545209238),(401749010,68555472708775851650062638115203150586632901729012162098403723566120),(401748984,29105294498020553137797195660288860331401712210088931411363988470399465676),(401748983,(-68555472708775851650062638115203150586632901729012162098403723566120)),(401748958,68555472708775851650062638115203150586632901729012162098403723566120),(401748957,(-205667387019259071337326921611255128962691193066669814322861966199358)),(387952685,(-68555472708775851650062638115203150586632901729012162098403723566120)),(387952659,29104677494890599766473474373972880253753378229783956281310979273193694120),(387951956,(-342780270225336400733896756253619368784656210179448076587931516006078)),(387951930,58210588997655937717761253047835866014455311554848945047858499973519783958),(387951929,29104883161954655095409354604079141849168995407606952406222621458044732520),(387951903,29104883161954655095409354604079141849168995407606952406222621458044732520),(387951227,(-68555472708775851650062638115203150586632901729012162098403723566120)),(387951201,29104677494890599766473474373972880253753378229783956281310979273193694120),(387951200,29104540383783700059517592385428345550049132100034823297256316802760584800),(387951174,29104540383783700059517592385428345550049132100034823297256316802760584800),(387933002,68555472708775851650062638115203150586632901729012162098403723566120),(387932976,29104883161954655095409354604079141849168995407606952406222621458044732520),(387932273,342780270225336400733896756253619368784656210179448076587931516006078),(387932247,58211206006437798854468669846158227404350817198536390662047458465689841680),(387932246,(-68556280119552115455338377076551424716561443933685759660391533090038)),(387932220,29105020274676378256745860091805522184561378470822001600692685894015337238),(387931544,68555472708775851650062638115203150586632901729012162098403723566120),(387931518,29104883161954655095409354604079141849168995407606952406222621458044732520),(387931517,(-68555472708775851650062638115203150586632901729012162098403723566120)),(387931491,29104677494890599766473474373972880253753378229783956281310979273193694120),(387421245,29104677494890599766473474373972880253753378229783956281310979273193694120),(387421244,137111268381481838757222091580066014518779173528569226877484562293198),(387421218,29105088830472052103842983099820203713962476869471469156377450594304082440),(387420516,29105157385460314033566284983534707228552279087201064039844667687333285600),(387420515,29106117171282734959721407169604047625495414786929505516702349836585439758),(387420489,87318008752794497515953681179758927526042136528214808847563484669896389524),(387420488,29105088828534263578216886655261791756023828170257814402439382332201407960),(387420462,29105157385460314033566284983534707228552279087201064039844667687333285600),(387419786,137111268381481838757222091580066014518779173528569226877484562293198),(387419760,29105088830472052103842983099820203713962476869471469156377450594304082440),(387419759,29104608939094927060486367214519415390889446083512156724246200192354967042),(387419733,29104677494890599766473474373972880253753378229783956281310979273193694120),(387401562,29105225941740433585681740321911783779976995648644997725604328078866375638),(387401561,68556118637777232580104830031189114443912019538100587445377403906160),(387401536,205666579608482807532051182649906854832762650861996216760874156675440),(387401535,58211137452095472392432813754429463994058655994230823508542473145217524442),(387401509,68556118637777232580104830031189114443912019538100587445377403906160),(387400833,29105980062275125332578982098674518794680481777580892275493574005068330282),(387400832,754121826553933742898033515209234732307130574945130498296033663939842),(387400807,342779785778490272385717832641930808000241038045319381706620821643118),(387400806,174640816527715864448319568253235903518200588955601996299638721015347099602),(387400805,342779785778490272385717832641930808000241038045319381706620821643118),(387400780,754121826553933742898033515209234732307130574945130498296033663939842),(387400779,29105980062275125332578982098674518794680481777580892275493574005068330282),(387400103,68556118637777232580104830031189114443912019538100587445377403906160),(387400077,58211137452095472392432813754429463994058655994230823508542473145217524442),(387400076,205666579608482807532051182649906854832762650861996216760874156675440),(387400051,68556118637777232580104830031189114443912019538100587445377403906160),(387400050,29105225941740433585681740321911783779976995648644997725604328078866375638),(386870121,29104677494890599766473474373972880253753378229783956281310979273193694120),(386870095,(-68555472708775851650062638115203150586632901729012162098403723566120)),(386870094,29104883161954655095409354604079141849168995407606952406222621458044732520),(386870068,68555472708775851650062638115203150586632901729012162098403723566120),(386869392,29105020274676378256745860091805522184561378470822001600692685894015337238),(386869366,(-68556280119552115455338377076551424716561443933685759660391533090038)),(386869365,58211206006437798854468669846158227404350817198536390662047458465689841680),(386869339,342780270225336400733896756253619368784656210179448076587931516006078),(386868636,29104883161954655095409354604079141849168995407606952406222621458044732520),(386868610,68555472708775851650062638115203150586632901729012162098403723566120),(373072338,(-68555472708775851650062638115203150586632901729012162098403723566120)),(373072337,68555311227000968774829091069840840313983477333426989883389594382242),(373072311,137111268381481838757222091580066014518779173528569226877484562293198),(373071609,137111106899706955881988544534703704246129749132984054662470433109320),(373071608,205666579608482807532051182649906854832762650861996216760874156675440),(373071582,274223990105784285278558379177067944068094766245762316927539982916040),(373052655,(-205667387019259071337326921611255128962691193066669814322861966199358)),(373052654,68555472708775851650062638115203150586632901729012162098403723566120),(373052629,(-68555472708775851650062638115203150586632901729012162098403723566120)),(373052628,29105294498020553137797195660288860331401712210088931411363988470399465676),(373052602,68555472708775851650062638115203150586632901729012162098403723566120),(373051926,411335258487266124035780470757133958586873939774331543805024545209238),(373051925,205667064055328935880230106261595415617177822996124911642184851038400),(373051900,137111106899706955881988544534703704246129749132984054662470433109320),(373051899,29106322842868320304678691742897239923493684857463522045409435042107613762),(373051873,205667064055328935880230106261595415617177822996124911642184851038400),(372521214,29104677494890599766473474373972880253753378229783956281310979273193694120),(372521188,(-137110783935776820424891729185043990900616379062439151981793317948362)),(372521187,29104814605674535543293899265702065297744278846163018720462961066511642482),(372521161,68555311227000968774829091069840840313983477333426989883389594382242),(372520485,(-137111752828327967105401015191754575303194345662697921758795256656158)),(372520459,137111106899706955881988544534703704246129749132984054662470433109320),(372520458,29105431608320042068489272373094433686831828411295859721821088953023051078),(372520432,205666579608482807532051182649906854832762650861996216760874156675440),(14900057,(-205668032950162305280316817450176232697046692382621459947825564986960)),(14900031,29105294499473900522858462576574778450510649404432831813543767850215893640),(14900030,(-274223828622868292387476270915039096629192964182178524726906403714038)),(14900004,(-137112075794540325282075255723284521325998618519480602968111147057880)),(14899328,(-68555795672705987107159453464862863932146271799557064779080838727078)),(14899302,29104814606643428094440579774988072008328681424129618979232738068450350278),(14899301,29104814606643428094440579774988072008328681424129618979232738068450350278),(14899275,29104746050847755388453472615534607145464749277857819422167958987611623200),(14880374,1028339195859401497800570601998279844800983992120149909497276743861920),(14880348,58212508579797215134704096276846490901509122617397875276070395495044532004),(14880347,685559733044841360871949584706008750146256324145375430471333037379760),(14880321,(-274228350149080600598236207902289929741465606879428065298088709976244)),(14879645,342778655400740910094549013191321143481470366595239041200346528492556),(14879619,58210863220515665752684240437395592472734860878943740729834921239209549436),(14879618,(-685558118215301047023170030483592238136198034570013520226290234974716)),(14879592,58210383328977058934444749318547758787351557443560032712531455823131250160),(14368616,205668032950162305280316817450176232697046692382621459947825564986960),(14368590,274225927908003282634962074760793699235440918710768495756087504822360),(14368589,137111752828327967105401015191754575303194345662697921758795256656158),(14368563,137112075794540325282075255723284521325998618519480602968111147057880),(14367887,68555795672705987107159453464862863932146271799557064779080838727078),(14367861,137112237277456318173157363985313368764900420583064395168744726259882),(14367860,(-68555795672705987107159453464862863932146271799557064779080838727078)),(14367834,(-68555957155621979998241561726891711371048073863140856979714417929080)),(14348933,1234011104403731767332808899380119269709695450216070644405701566305360),(14348907,58215936444993767410637672906863786130607694406605818256868302995868918236),(14348906,822672454768002697377437311086344142529319539194569900535769007984478),(14348881,1234011104403731767332808899380119269709695450216070644405701566305360),(14348880,1371133353646703944472331476213305106442452628649337947557206301624846),(14348204,411335742934112252383959394368822519371289111908460238686335239572198),(14348178,58212782810246654295118151430669399064328177203405274446981580222670508092),(14348177,(-411335742934112252383959394368822519371289111908460238686335239572198)),(14348152,411335742934112252383959394368822519371289111908460238686335239572198),(14348151,(-685565869399452872915640514699009558102334878749988261301938696028886)),(14329224,274225927908003282634962074760793699235440918710768495756087504822360),(14329198,205668032950162305280316817450176232697046692382621459947825564986960),(14329197,137112075794540325282075255723284521325998618519480602968111147057880),(14328495,137112237277456318173157363985313368764900420583064395168744726259882),(14328469,68555795672705987107159453464862863932146271799557064779080838727078),(14328468,(-68555957155621979998241561726891711371048073863140856979714417929080)),(551879,(-68555957155621979998241561726891711371048073863140856979714417929080)),(551853,29104883162923549928778754690790330429986075276476338902770927098758681080),(551150,(-342782692480107089957130026566883415809327837158359886890218140391802)),(551124,58211000342441947457326412717543054246912277704295308367331720885869358722),(551123,29105088831440950360553182259757328274277952357740449192083820024650906680),(551097,29105088831440950360553182259757328274277952357740449192083820024650906680),(550421,(-68555957155621979998241561726891711371048073863140856979714417929080)),(550395,29104883162923549928778754690790330429986075276476338902770927098758681080),(550394,29104746050847755388453472615534607145464749277857819422167958987611623200),(550368,29104746050847755388453472615534607145464749277857819422167958987611623200),(532196,342779462814560136928621017292271094654727667974774479025943706482160),(532170,58211000335982608755955442103768852398424780379533507379637954258369718960),(531467,1713911847569093312490720168295243438046892970442530974606328333809204),(531441,116425497093441859290479823944345845836600203621572207332100782082314529680),(531440,(-342783499893165576481983190710101922616547282149271262980844725156484)),(531414,58211068900659861240631483151129660606006715875255276583966041967913239684),(530738,342779462814560136928621017292271094654727667974774479025943706482160),(530712,58211000335982608755955442103768852398424780379533507379637954258369718960),(530711,(-342779462814560136928621017292271094654727667974774479025943706482160)),(530685,58210383328977058934444749318547758787351557443560032712531455823131250160),(20439,29104883162923549928778754690790330429986075276476338902770927098758681080),(20438,137112237277456318173157363985313368764900420583064395168744726259882),(20412,29105294501411702741855818980270362176265816750585296819722596397737799960),(19710,29105363056884408094366669969682541399918007764087432292726631011828490400),(19709,29106322849489149909850294747265757718914066820663817092199570160197570922),(19683,87318625784991623389062760141542299591845475515201586465728892232154707516),(19682,29105294499473900522858462576574778450510649404432831813543767850215893640),(19656,29105363056884408094366669969682541399918007764087432292726631011828490400),(18980,137112237277456318173157363985313368764900420583064395168744726259882),(18954,29105294501411702741855818980270362176265816750585296819722596397737799960),(18953,29104814606643428094440579774988072008328681424129618979232738068450350278),(18927,29104883162923549928778754690790330429986075276476338902770927098758681080),(756,87317528855926949905428980441985201789802050271577875752867014245337430726),(755,479895898655059378020228487719025655683678670332835926693422620251002),(730,29106048613872237658243660662407520464406179454814121750602183170759199158),(729,145532505519458381527287907524246544904593972297549408291348207208206675674),(703,479895898655059378020228487719025655683678670332835926693422620251002),(27,87319928366586686262533145773119634179543717423258388778129541687715367636),(26,29110299160405142280014363539430398028400845784788490486341984478379257318),(1,29107214080323314611845633700271712450998473212965043462526627644828638364),(0,232863471777865847045224174897440021657874420971807155240278920136879279714)]
def codeData:List (List ℤ):=[[0,(-387420489),(-19683),0,0,0,0,0,0,0,0,0,0],[387420489,0,0,0,0,0,0,0,0,0,0,0,0],[19683,0,0,19683,0,0,0,0,0,0,0,0,0],[0,0,(-19683),0,0,0,0,531441,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,(-1),0,(-27),0,0,0,0,0,0],[0,0,0,0,0,27,0,0,27,0,0,0,0],[0,0,0,(-531441),0,0,0,0,0,0,14348907,0,0],[0,0,0,0,0,0,(-27),0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,(-14348907),0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,(-729)],[0,0,0,0,0,0,0,0,0,0,0,729,0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2,3]),8191),((1,[0,1,2]),8191),((2,[0,1,2,3,4]),8191),((3,[0,2,3,4,6,7]),8189),((4,[2,3,4,5,6]),8188),((5,[4,5,6,8]),8184),((6,[3,4,5,6,7,8,9]),8184),((7,[3,6,7,9,10]),8168),((8,[5,6,8,9,12]),8160),((9,[6,7,8,9,10,11,12]),8128),((10,[7,9,10,11]),8064),((11,[9,10,11,12]),7936),((12,[8,9,11,12]),6912)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 13 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 13 opts):=by decide +kernel
theorem hreq:(8191:ℕ)=HuckelBitEnum70.mask (List.finRange 13):=by decide +kernel
def rad:ℕ:=7^13*(1+3)^13
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=13:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 14 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187),(8,8183)],[(3,8188),(5,8186),(6,8185),(9,8182),(10,8181),(12,8179)],[(7,8184),(11,8180),(13,8178),(14,8177),(19,8172),(21,8170),(22,8169),(25,8166),(26,8165),(28,8163)],[(15,8176),(23,8168),(27,8164),(30,8161),(71,8120),(75,8116),(78,8113),(83,8108),(86,8105),(90,8101),(135,8056),(139,8052),(142,8049),(147,8044),(150,8041),(154,8037)],[(31,8160),(47,8144),(55,8136),(59,8132),(79,8112),(87,8104),(91,8100),(103,8088),(107,8084),(115,8076),(143,8048),(151,8040),(155,8036),(167,8024),(171,8020),(179,8012),(199,7992),(203,7988),(211,7980)],[(63,8128),(95,8096),(111,8080),(119,8072),(159,8032),(175,8016),(183,8008),(207,7984),(215,7976),(231,7960),(287,7904),(303,7888),(311,7880),(335,7856),(343,7848),(359,7832),(399,7792),(407,7784),(423,7768),(455,7736)],[(127,8064),(191,8000),(223,7968),(239,7952),(247,7944),(319,7872),(351,7840),(367,7824),(375,7816),(415,7776),(431,7760),(439,7752),(463,7728),(471,7720),(487,7704),(575,7616),(607,7584),(623,7568),(631,7560),(671,7520),(687,7504),(695,7496),(719,7472),(727,7464),(743,7448),(799,7392),(815,7376),(823,7368),(847,7344),(855,7336),(871,7320),(911,7280),(919,7272),(935,7256),(967,7224)],[(255,7936),(383,7808),(447,7744),(479,7712),(503,7688),(639,7552),(703,7488),(735,7456),(759,7432),(831,7360),(863,7328),(887,7304),(927,7264),(951,7240),(983,7208),(1151,7040),(1215,6976),(1247,6944),(1271,6920),(1343,6848),(1375,6816),(1399,6792),(1439,6752),(1463,6728),(1495,6696),(1599,6592),(1631,6560),(1655,6536),(1695,6496),(1719,6472),(1751,6440),(1823,6368),(1847,6344),(1879,6312),(1943,6248)],[(511,7680),(767,7424),(895,7296),(959,7232),(991,7200),(1279,6912),(1407,6784),(1471,6720),(1503,6688),(1663,6528),(1727,6464),(1759,6432),(1855,6336),(1887,6304),(1951,6240),(4351,3840),(4479,3712),(4543,3648),(4575,3616),(4735,3456),(4799,3392),(4831,3360),(4927,3264),(4959,3232),(5023,3168),(5247,2944),(5311,2880),(5343,2848),(5439,2752),(5471,2720),(5535,2656),(5695,2496),(5727,2464),(5791,2400),(5919,2272)],[(1023,7168),(1535,6656),(1791,6400),(1919,6272),(1983,6208),(2559,5632),(2815,5376),(2943,5248),(3007,5184),(3327,4864),(3455,4736),(3519,4672),(3711,4480),(3775,4416),(3903,4288),(4607,3584),(4863,3328),(4991,3200),(5055,3136),(5375,2816),(5503,2688),(5567,2624),(5759,2432),(5823,2368),(5951,2240),(6399,1792),(6527,1664),(6591,1600),(6783,1408),(6847,1344),(6975,1216),(7295,896),(7359,832),(7487,704),(7743,448)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(3967,4224),(5119,3072),(5631,2560),(5887,2304),(6015,2176),(6655,1536),(6911,1280),(7039,1152),(7423,768),(7551,640),(7807,384)],[(4095,4096),(6143,2048),(7167,1024),(7679,512),(7935,256)],[(8191,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:SevenGram.compute (HuckelWidePack74.base rad:ℤ) d code preRows 8191 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 8191).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 8191 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (SevenGram.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 8191 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 14):(SevenLoss.balance (select k.val expectedTable) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 26→Fin 26→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 26) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 26) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤13
  · exact SevenLoss.certified A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end SevenPatch23
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch26
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1),(2,1)}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),(0,(-2),false),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,false),(1,1,true),(2,0,false),(2,0,true),(2,1,true)]
def lidx:Fin 13→Fin 26:=![0,1,3,5,7,8,10,12,15,17,19,21,23]
def ridx:Fin 13→Fin 26:=![16,9,18,2,11,4,6,13,14,20,22,25,24]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[1,3],[3,4,5],[5,6,7],[6,8],[0,1],[1,2,4],[4,7,9],[7,8,10],[0,2],[2,9],[9,10,12],[10,11],[11,12]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2],[0,1,2,3,4],[0,1,2,4,9],[1,3,4,5],[1,2,3,4,5,7,9],[3,4,5,6,7],[5,6,7,8],[4,5,6,7,8,9,10],[6,7,8,10],[2,4,7,9,10,12],[7,8,9,10,11,12],[10,11,12],[9,10,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,4,8,0,0,0,0,0,0,0,0,0,0],[4,0,5,0,5,0,0,0,0,0,0,0,0],[8,5,0,0,5,0,0,0,0,9,0,0,0],[0,0,0,0,1,1,0,0,0,0,0,0,0],[0,5,5,1,0,1,0,6,0,6,0,0,0],[0,0,0,1,1,0,2,2,0,0,0,0,0],[0,0,0,0,0,2,0,2,3,0,0,0,0],[0,0,0,0,6,2,2,0,7,6,7,0,0],[0,0,0,0,0,0,3,7,0,0,7,0,0],[0,0,9,0,6,0,0,6,0,0,10,0,10],[0,0,0,0,0,0,0,7,7,10,0,11,10],[0,0,0,0,0,0,0,0,0,0,11,0,12],[0,0,0,0,0,0,0,0,0,10,10,12,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([2,3,3,2,3,2,2,3,2,3,3,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,9),(1,11),(5,6),(15,16),(17,18),(19,20),(23,25)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,13),(13,3),(3,4),(4,1),(1,2),(2,0)],[(12,13),(13,3),(3,4),(4,1)],[(12,13),(13,3),(3,4),(4,1),(1,2)],[(12,13),(13,3)],[(12,13),(13,3),(3,4)],[(12,14),(14,5)],[(12,13),(13,3),(3,6)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7)],[(12,13),(13,10),(10,11),(11,8)],[(12,13),(13,10),(10,11),(11,8),(8,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,14)],[(12,13),(13,10),(10,11),(11,8),(8,18),(18,15)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7),(7,16)],[(12,13),(13,10),(10,20),(20,17)],[(12,13),(13,10),(10,11),(11,8),(8,18)],[(12,22),(22,19)],[(12,13),(13,10),(10,20)],[(12,22),(22,21)],[(12,22)],[(12,22),(22,19),(19,24),(24,23)],[(12,22),(22,19),(19,24)],[(12,22),(22,21),(21,25)]]
def paths (i:Fin 26):List (Fin 26×Fin 26):=pathList[i.val]?.getD []
def w (i j:Fin 13):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 13,(Finset.univ.filter (fun x:Fin 13=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(14880321,531441,14348880,2),(14348151,(-756),14348907,2),(551150,19709,531441,2),(531440,(-27),531467,2)],[(14880321,531441,14348880,20),(14348151,(-756),14348907,24),(551150,19709,531441,28),(531440,(-27),531467,24)],[(373072338,(-14348880),387421218,2),(372540168,(-14880348),387420516,2),(14900057,551124,14348933,2),(14900030,551124,14348906,2),(14900004,551124,14348880,2),(14880321,531441,14348880,76),(14879618,530712,14348906,2),(14348177,(-532170),14880347,2),(14348151,(-756),14348907,106),(551150,19709,531441,146),(531440,(-27),531467,108),(530711,(-20412),551123,2)],[(387971639,551124,387420515,2),(387951929,531414,387420515,2),(386889049,(-531414),387420463,2),(386869339,(-551124),387420463,2),(373072338,(-14348178),387420516,18),(372540168,(-14880348),387420516,14),(14900057,551124,14348933,14),(14900030,19682,14880348,14),(14900004,531414,14368590,12),(14880321,531414,14348907,136),(14879618,(-1),14879619,14),(14367834,19656,14348178,2),(14348177,(-756),14348933,14),(14348151,(-756),14348907,214),(14328468,(-19710),14348178,2),(551879,19709,532170,2),(551150,19709,531441,352),(550421,19709,530712,2),(531440,26,531414,228),(530711,(-703),531414,16)],[(387971639,551124,387420515,14),(387951929,(-1),387951930,10),(386889049,1,386889048,10),(386869339,(-551124),387420463,14),(373072338,(-14348178),387420516,50),(373072312,1,373072311,2),(372540871,(-14879592),387420463,2),(372540168,(-14880348),387420516,32),(372520485,(-14880348),387400833,2),(372520459,(-14880374),387400833,2),(372520432,(-14880348),387400780,2),(14900057,19709,14880348,32),(14900030,19682,14880348,34),(14900004,19656,14880348,24),(14899328,18980,14880348,2),(14880321,(-27),14880348,114),(14879618,(-756),14880374,34),(14367860,19682,14348178,2),(14367834,19656,14348178,8),(14348177,(-1),14348178,32),(14348151,(-756),14348907,198),(14328468,(-19710),14348178,8),(551879,19709,532170,12),(551150,19709,531441,392),(550421,19709,530712,12),(531440,(-1),531441,226),(530711,(-1),530712,42)],[(387971639,19709,387951930,26),(387951929,532196,387419733,14),(387951200,530685,387420515,2),(386889778,14348881,372540897,2),(386889049,(-531467),387420516,14),(386869339,(-551124),387420463,26),(373092021,20439,373071582,2),(373072338,756,373071582,46),(373072312,1,373072311,8),(373052655,(-18927),373071582,2),(372540871,(-550394),373091265,8),(372540168,(-14348880),386889048,26),(372520485,(-551124),373071609,6),(372520459,(-14899301),387419760,8),(372520432,(-14880374),387400806,8),(14900057,(-372540141),387440198,26),(14900030,(-1),14900031,32),(14900004,531414,14368590,18),(14899328,19683,14879645,6),(14880321,531414,14348907,38),(14879618,(-730),14880348,32),(14367860,19682,14348178,6),(14367834,19656,14348178,8),(14348177,(-756),14348933,26),(14348151,(-756),14348907,76),(14328468,(-19710),14348178,8),(551879,26,551853,18),(551150,19709,531441,172),(550421,19709,530712,18),(531440,(-27),531467,88),(530711,(-1),530712,40)],[(387972368,756,387971612,2),(387971639,551124,387420515,10),(387970910,19709,387951201,2),(387951929,530685,387421244,4),(387951200,530685,387420515,2),(387951200,26,387951174,2),(386889778,(-531414),387421192,4),(386889049,(-531414),387420463,4),(386870068,(-530738),387400806,2),(386869339,(-550394),387419733,10),(386868610,14328495,372540115,2),(373092021,(-14329224),387421245,2),(373072338,(-14879592),387951930,2),(373072338,(-14348880),387421218,8),(373072312,1,373072311,6),(373052655,27,373052628,2),(373052629,(-14368589),387421218,2),(372540871,1,372540870,8),(372540168,(-14348907),386889075,4),(372521161,(-14880374),387401535,2),(372520485,(-14900031),387420516,4),(372520459,(-551123),373071582,8),(372520432,(-14880348),387400780,6),(14900057,756,14899301,6),(14900030,551097,14348933,8),(14900004,(-372540141),387440145,4),(14899328,(-703),14900031,2),(14880321,(-372540141),387420462,4),(14879618,(-372540870),387420488,2),(14879618,(-730),14880348,6),(14367860,(-373071609),387439469,2),(14367834,18953,14348881,2),(14348177,(-729),14348906,6),(14348151,(-756),14348907,10),(14328468,(-20412),14348880,2),(551879,(-387400077),387951956,4),(551150,(-386869365),387420515,20),(550421,(-387401535),387951956,4),(531440,(-387420490),387951930,8),(530711,(-386889777),387420488,7),(530711,(-19683),550394,1)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 215885 14 [(387972368,(-83959845263487861219425532989302992798368499229964516450876543525282)),(387972342,36251678228991662362750249083888830405735141470005937729927087925271518210),(387971639,(-419801754230035584681652740008030888560561033451916335777868402149132)),(387971613,72504615864218293549977677807765688637615125772333834867865741643130916108),(387971612,36251762189420290018758556150016671063932208283528545792853338014063783720),(387971586,36251762189420290018758556150016671063932208283528545792853338014063783720),(387970910,(-83959845263487861219425532989302992798368499229964516450876543525282)),(387970884,36251678228991662362750249083888830405735141470005937729927087925271518210),(387970883,36251510309106680814433801229857331806537163649520239197027866950998059704),(387970857,36251510309106680814433801229857331806537163649520239197027866950998059704),(387952685,167919884981548316447854031498599197977820485698532899220974273458506),(387952659,36252265950630873946651378590660337035821679851525088179162086767947125848),(387951956,839604480738788892497987248019795256282271288507491675787924185730556),(387951930,72506295085624946641131899627428373196808072119924031290640967503315625760),(387951929,(-167921051711235706848094951337411501628565489005825966826814274092830)),(387951903,36252181992535708367619451122154014190291817355319740862736828060909697430),(387951227,167919884981548316447854031498599197977820485698532899220974273458506),(387951201,36252265950630873946651378590660337035821679851525088179162086767947125848),(387951200,(-167919884981548316447854031498599197977820485698532899220974273458506)),(387951174,36251930109305271567075004004048169663130186104014244325752558988337242226),(387440928,36251594269146398874889029658355841102742343101506707765410637048727992928),(387440927,167919884981548316447854031498599197977820485698532899220974273458506),(387440901,36252098030745892398334930736628838436623702031039389646262865793673667342),(387440199,36251846150043373598457097178840167817236770035494943555893914739545611040),(387440198,36252853674798003531219121657749017573682917488805289075012403629067132388),(387440172,108758477077966207191654112534122739595830829658322878434160841767761764876),(387440171,36251762189420290018758556150016671063932208283528545792853338014063783720),(387440145,36251846150043373598457097178840167817236770035494943555893914739545611040),(387439469,167919884981548316447854031498599197977820485698532899220974273458506),(387439443,36252098030745892398334930736628838436623702031039389646262865793673667342),(387439442,36251510309106680814433801229857331806537163649520239197027866950998059704),(387439416,36251594269146398874889029658355841102742343101506707765410637048727992928),(387421245,72504447943749947833514142313139338683212879506824758236556721456608717374),(387421244,335841325602379576374586612167372691493747510843853409527779609883622),(387421219,36251930109305271567075004004048169663130186104014244325752558988337242226),(387421218,108759400648903694210376885849374979073928071010049154616209947562919203200),(387421192,335841325602379576374586612167372691493747510843853409527779609883622),(387420516,72504951714294413846808853903321484493338302035654849089190008900943080570),(387420515,36254113093089238273512448505274359006516254764604290427904139442405928330),(387420490,36252181992535708367619451122154014190291817355319740862736828060909697430),(387420489,326287101949908169483073531258191720430034256664476660740612516305648223892),(387420488,36252181992535708367619451122154014190291817355319740862736828060909697430),(387420463,36254113093089238273512448505274359006516254764604290427904139442405928330),(387420462,72504951714294413846808853903321484493338302035654849089190008900943080570),(387419786,335841325602379576374586612167372691493747510843853409527779609883622),(387419760,108759400648903694210376885849374979073928071010049154616209947562919203200),(387419759,36251930109305271567075004004048169663130186104014244325752558988337242226),(387419734,335841325602379576374586612167372691493747510843853409527779609883622),(387419733,72504447943749947833514142313139338683212879506824758236556721456608717374),(387401562,36251594269146398874889029658355841102742343101506707765410637048727992928),(387401536,36251510309106680814433801229857331806537163649520239197027866950998059704),(387401535,36252098030745892398334930736628838436623702031039389646262865793673667342),(387401509,167919884981548316447854031498599197977820485698532899220974273458506),(387400833,36251846150043373598457097178840167817236770035494943555893914739545611040),(387400807,36251762189420290018758556150016671063932208283528545792853338014063783720),(387400806,108758477077966207191654112534122739595830829658322878434160841767761764876),(387400780,36252853674798003531219121657749017573682917488805289075012403629067132388),(387400779,36251846150043373598457097178840167817236770035494943555893914739545611040),(387400077,36252098030745892398334930736628838436623702031039389646262865793673667342),(387400051,167919884981548316447854031498599197977820485698532899220974273458506),(387400050,36251594269146398874889029658355841102742343101506707765410637048727992928),(386889804,36251930109305271567075004004048169663130186104014244325752558988337242226),(386889778,(-167919884981548316447854031498599197977820485698532899220974273458506)),(386889777,36252265950630873946651378590660337035821679851525088179162086767947125848),(386889751,167919884981548316447854031498599197977820485698532899220974273458506),(386889075,36252181992535708367619451122154014190291817355319740862736828060909697430),(386889049,(-167921051711235706848094951337411501628565489005825966826814274092830)),(386889048,72506295085624946641131899627428373196808072119924031290640967503315625760),(386889022,839604480738788892497987248019795256282271288507491675787924185730556),(386888319,36252265950630873946651378590660337035821679851525088179162086767947125848),(386888293,167919884981548316447854031498599197977820485698532899220974273458506),(386870121,36251510309106680814433801229857331806537163649520239197027866950998059704),(386870095,36251510309106680814433801229857331806537163649520239197027866950998059704),(386870094,36251678228991662362750249083888830405735141470005937729927087925271518210),(386870068,(-83959845263487861219425532989302992798368499229964516450876543525282)),(386869392,36251762189420290018758556150016671063932208283528545792853338014063783720),(386869366,36251762189420290018758556150016671063932208283528545792853338014063783720),(386869365,72504615864218293549977677807765688637615125772333834867865741643130916108),(386869339,(-419801754230035584681652740008030888560561033451916335777868402149132)),(386868636,36251678228991662362750249083888830405735141470005937729927087925271518210),(386868610,(-83959845263487861219425532989302992798368499229964516450876543525282)),(373092021,(-83960039718060455228428498509296205179451986468568382770097729933224)),(373092020,83959845263487861219425532989302992798368499229964516450876543525282),(373091994,167920468345716463535494626349954402246265509076631309020186522198734),(373091292,167920273891143869526491660829961189865182021838027442700965335790792),(373091291,251880313609204324754920159339257395044634008306595825471063065724016),(373091265,335842686790692852587906009502468162542258268587006957239958053648200),(373072338,(-419803698783868104207572462330583458991371771124264541296674597807806)),(373072337,251880313609204324754920159339257395044634008306595825471063065724016),(373072312,(-251880313609204324754920159339257395044634008306595825471063065724016)),(373072311,36253525364060697085632730808956558988869082378032712764302113299971804430),(373072285,251880313609204324754920159339257395044634008306595825471063065724016),(373071609,839608369850957600931326436556274117362643978757167051017678983106198),(373071608,755643274291041046869317829671686747452074298731630225411986455163008),(373071583,503761210583927892822440643665971889471567996542386308748753883342128),(373071582,36255456479781826420056202738474155526797624972968897264647336897631009858),(373071556,755643274291041046869317829671686747452074298731630225411986455163008),(373052655,(-83960039718060455228428498509296205179451986468568382770097729933224)),(373052629,(-83959845263487861219425532989302992798368499229964516450876543525282)),(373052628,167920468345716463535494626349954402246265509076631309020186522198734),(373052602,83959845263487861219425532989302992798368499229964516450876543525282),(373051926,167920273891143869526491660829961189865182021838027442700965335790792),(373051900,167919884981548316447854031498599197977820485698532899220974273458506),(373051899,335842686790692852587906009502468162542258268587006957239958053648200),(373051873,251880313609204324754920159339257395044634008306595825471063065724016),(372540897,36252014070317264742326623670500997778426635217516781583336615704881401832),(372540871,(-335840158872692185974345692328560387843002507536560341921939609249298)),(372540870,36252265950630873946651378590660337035821679851525088179162086767947125848),(372540844,167919884981548316447854031498599197977820485698532899220974273458506),(372540168,(-167922218443625292827451653016411865182137802959279400212356028295598)),(372540142,335840936692784023295948982836010699606385974704358866047788547551336),(372540141,36253189519623808483950850945920390063243604247470243109253681172412059366),(372540115,503761210583927892822440643665971889471567996542386308748753883342128),(372521214,36251594269146398874889029658355841102742343101506707765410637048727992928),(372521188,36251678228991662362750249083888830405735141470005937729927087925271518210),(372521187,36251678228991662362750249083888830405735141470005937729927087925271518210),(372521161,(-83959845263487861219425532989302992798368499229964516450876543525282)),(372520485,(-167920273891143869526491660829961189865182021838027442700965335790792)),(372520459,(-335840158872692185974345692328560387843002507536560341921939609249298)),(372520458,36252265950630873946651378590660337035821679851525088179162086767947125848),(372520432,(-251880313609204324754920159339257395044634008306595825471063065724016)),(14900057,(-251882063707113154046877186005714857980506302189243916663232571820880)),(14900031,36252517836194780930765201053623707679488950541670741443544720062500421640),(14900030,(-335842492334769162353943313846373055047319824797306842913321364086390)),(14900004,(-167921440623533455505848362508961553418754335791480876086507089993560)),(14899328,(-83960428627656008307066127840658197066813522608062926250088792265510)),(14899302,36251930110472001254465404244968008475433836849017551618820164828337876550),(14899301,36251930110472001254465404244968008475433836849017551618820164828337876550),(14899275,36251846150043373598457097178840167817236770035494943555893914739545611040),(14880374,503764710783798852598026421030900698761751840006406774718815864817040),(14880348,36253441411604795628215958676229008573369904401984439384168405402398390130),(14880347,335843270160265397092178058521939145342997504214925898632308774823480),(14880321,(-167923385189525887994401211055378235580719379927527075839657792882890)),(14879645,167921051711235706848094951337411501628565489005825966826814274092830),(14879619,36252517836194780930765201053623707679488950541670741443544720062500421640),(14879618,(-335842492334769162353943313846373055047319824797306842913321364086390)),(14879592,36252265954131073817611154176437701964630970035368552199628056829928600760),(14368616,251882063707113154046877186005714857980506302189243916663232571820880),(14368590,335845020270334139346768211412260720010024104561271984058822788151000),(14368589,167921051711235706848094951337411501628565489005825966826814274092830),(14368563,167921440623533455505848362508961553418754335791480876086507089993560),(14367887,83960428627656008307066127840658197066813522608062926250088792265510),(14367861,167921635079457145739811058165056660913692779581180990413143779555370),(14367860,(-83960428627656008307066127840658197066813522608062926250088792265510)),(14367834,(-83960623083579698541028823496753304561751966397763040576725481827320)),(14348933,755648524600980748899493759926937131409284742541996776808562449965440),(14348907,36255708387513954156046906196845927264125466507520276082123360497305917190),(14348906,503764710783798852598026421030900698761751840006406774718815864817040),(14348881,755648524600980748899493759926937131409284742541996776808562449965440),(14348880,839614203561545207712321732784669593591369111672258641716263694965890),(14348204,251882063707113154046877186005714857980506302189243916663232571820880),(14348178,36253777258375176031097560034593311155664581452689347002237890739199868650),(14348177,(-251882063707113154046877186005714857980506302189243916663232571820880)),(14348152,251882063707113154046877186005714857980506302189243916663232571820880),(14348151,(-419806615635784131049822495100035059162704153372608875287591807054330)),(14329224,335845020270334139346768211412260720010024104561271984058822788151000),(14329198,251882063707113154046877186005714857980506302189243916663232571820880),(14329197,167921440623533455505848362508961553418754335791480876086507089993560),(14328495,167921635079457145739811058165056660913692779581180990413143779555370),(14328469,83960428627656008307066127840658197066813522608062926250088792265510),(14328468,(-83960623083579698541028823496753304561751966397763040576725481827320)),(551879,(-167921440620831259926732580668773493515927025145320510306805336425116)),(551853,72504112103007709622084855367122022665725654204337292481556992889247573980),(551150,(-839615175816393432431875387998306473728204007806283008245766492882232)),(551124,145011498695595011533467641770933689074417772147431095349036645954454023288),(551123,72504783787992387267002559000985723715674183965509783076140192372201750256),(551097,72504783787992387267002559000985723715674183965509783076140192372201750256),(550421,(-167921440620831259926732580668773493515927025145320510306805336425116)),(550395,72504112103007709622084855367122022665725654204337292481556992889247573980),(550394,72503776259737554761085179820517668842358843501045327376189953718945185552),(550368,72503776259737554761085179820517668842358843501045327376189953718945185552),(532196,335843270154860999675546604353823366810703291965105367039170302388428),(532170,72505287558536846524800499803661997323856285227773529044124114391813263824),(531467,1679232296217244404609200173652750108837032763925926122387964765032856),(531441,145014857187994965123880664439638119363884702139593562937672147915526388080),(531440,(-335847937106036952034713393925834325031762924647194040229672520885684)),(531414,72505623408807449767390352333718426658841410522724612515046830827054149764),(530738,335843270154860999675546604353823366810703291965105367039170302388428),(530712,72505287558536846524800499803661997323856285227773529044124114391813263824),(530711,(-335843270154860999675546604353823366810703291965105367039170302388428)),(530685,72504615868885225810523432750244732566787969528491252341765097246866593788),(20439,72504196062464063514392996155025680606726565211300382951529963774728766976),(20438,335843853520380242988146929341280466193003271894300024845798054282524),(20412,72505203598497135219842042162669360229594427042353405360390709718806180228),(19710,72505371516243099806083769518757148619334357535132090705640113406034791512),(19709,72507722439746583803205695438403108502750369640284085006381969771532310642),(19683,217522327753650655834491928940603329186352016733536412611332329879088339920),(19682,72505203591107805615863453973123066842033793037300978146023682419047663966),(19656,72505371516243099806083769518757148619334357535132090705640113406034791512),(18980,335843853520380242988146929341280466193003271894300024845798054282524),(18954,72505203598497135219842042162669360229594427042353405360390709718806180228),(18953,72504028140051163965409934740677008099753888135053633972015424782010909568),(18927,72504196062464063514392996155025680606726565211300382951529963774728766976),(756,145011666615285534455898276546487691390448352202162358021455760590284351540),(755,671691401722676407550682167963228414670010831858074733795037422048084),(730,72505371512159516851570302068074404253535421602789983971990509233321756796),(729,217522579642520367115090691643652118821995747735401187964003971664979550048),(703,671691401722676407550682167963228414670010831858074733795037422048084),(27,145014521334418609827409499325097789344969468884192040172687139433455639566),(26,72511248861365448316080433216471913377450871916152922913138853049146876972),(1,72506882822042834546991849853899384496671581559307160918598358205368932244),(0,344425409701326922170777674184928472295205331483560948847963315131333402997)]
def codeData:List (List ℤ):=[[0,0,19683,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0],[(-19683),0,0,0,0,0,0,0,0,531441,0,0,0],[0,(-1),0,0,(-27),0,0,0,0,0,0,0,0],[0,0,0,27,0,27,0,0,0,0,0,0,0],[0,0,0,0,(-27),0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,729,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,(-729),0,0,0,0,0,0],[0,0,(-531441),0,0,0,0,0,0,0,14348907,0,14348907],[0,0,0,0,0,0,0,0,0,(-14348907),0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,387420489],[0,0,0,0,0,0,0,0,0,(-14348907),0,(-387420489),0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2]),8191),((1,[0,1,2,3,4]),8191),((2,[0,1,2,4,9]),8191),((3,[1,3,4,5]),8190),((4,[1,2,3,4,5,7,9]),8190),((5,[3,4,5,6,7]),8188),((6,[5,6,7,8]),8180),((7,[4,5,6,7,8,9,10]),8180),((8,[6,7,8,10]),8148),((9,[2,4,7,9,10,12]),8084),((10,[7,8,9,10,11,12]),8064),((11,[10,11,12]),7680),((12,[9,10,11,12]),7680)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 13 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 13 opts):=by decide +kernel
theorem hreq:(8191:ℕ)=HuckelBitEnum70.mask (List.finRange 13):=by decide +kernel
def rad:ℕ:=7^13*(1+3)^13
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=13:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 14 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187)],[(3,8188),(5,8186),(6,8185),(9,8182),(10,8181),(12,8179),(17,8174),(18,8173),(20,8171)],[(7,8184),(11,8180),(13,8178),(14,8177),(19,8172),(21,8170),(22,8169),(25,8166),(26,8165),(28,8163),(515,7676),(517,7674),(518,7673),(521,7670),(522,7669),(524,7667),(529,7662),(530,7661),(532,7659)],[(15,8176),(23,8168),(27,8164),(29,8162),(39,8152),(43,8148),(45,8146),(51,8140),(53,8138),(57,8134),(519,7672),(523,7668),(525,7666),(531,7660),(533,7658),(537,7654),(547,7644),(549,7642),(553,7638),(561,7630)],[(31,8160),(47,8144),(55,8136),(59,8132),(61,8130),(143,8048),(151,8040),(155,8036),(157,8034),(167,8024),(171,8020),(173,8018),(179,8012),(181,8010),(185,8006),(527,7664),(535,7656),(539,7652),(541,7650),(551,7640),(555,7636),(557,7634),(563,7628),(565,7626),(569,7622),(647,7544),(651,7540),(653,7538),(659,7532),(661,7530),(665,7526),(675,7516),(677,7514),(681,7510),(689,7502)],[(63,8128),(95,8096),(111,8080),(119,8072),(123,8068),(159,8032),(175,8016),(183,8008),(187,8004),(207,7984),(215,7976),(219,7972),(231,7960),(235,7956),(243,7948),(543,7648),(559,7632),(567,7624),(571,7620),(591,7600),(599,7592),(603,7588),(615,7576),(619,7572),(627,7564),(655,7536),(663,7528),(667,7524),(679,7512),(683,7508),(691,7500),(711,7480),(715,7476),(723,7468),(739,7452)],[(127,8064),(191,8000),(223,7968),(239,7952),(251,7940),(319,7872),(351,7840),(367,7824),(379,7812),(415,7776),(431,7760),(443,7748),(463,7728),(475,7716),(491,7700),(575,7616),(607,7584),(623,7568),(635,7556),(671,7520),(687,7504),(699,7492),(719,7472),(731,7460),(747,7444),(799,7392),(815,7376),(827,7364),(847,7344),(859,7332),(875,7316),(911,7280),(923,7268),(939,7252),(971,7220)],[(255,7936),(383,7808),(447,7744),(479,7712),(495,7696),(507,7684),(639,7552),(703,7488),(735,7456),(751,7440),(763,7428),(831,7360),(863,7328),(879,7312),(891,7300),(927,7264),(943,7248),(955,7236),(975,7216),(987,7204),(1003,7188),(1151,7040),(1215,6976),(1247,6944),(1263,6928),(1275,6916),(1343,6848),(1375,6816),(1391,6800),(1403,6788),(1439,6752),(1455,6736),(1467,6724),(1487,6704),(1499,6692),(1515,6676),(1599,6592),(1631,6560),(1647,6544),(1659,6532),(1695,6496),(1711,6480),(1723,6468),(1743,6448),(1755,6436),(1771,6420),(1823,6368),(1839,6352),(1851,6340),(1871,6320),(1883,6308),(1899,6292),(1935,6256),(1947,6244),(1963,6228),(1995,6196)],[(511,7680),(767,7424),(895,7296),(959,7232),(1007,7184),(1019,7172),(1279,6912),(1407,6784),(1471,6720),(1519,6672),(1531,6660),(1663,6528),(1727,6464),(1775,6416),(1787,6404),(1855,6336),(1903,6288),(1915,6276),(1967,6224),(1979,6212),(2027,6164)],[(1023,7168),(1535,6656),(1791,6400),(1919,6272),(2031,6160),(2043,6148),(4607,3584),(4863,3328),(4991,3200),(5103,3088),(5115,3076),(5375,2816),(5503,2688),(5615,2576),(5627,2564),(5759,2432),(5871,2320),(5883,2308),(5999,2192),(6011,2180),(6123,2068)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(3967,4224),(5119,3072),(5631,2560),(5887,2304),(6015,2176),(6655,1536),(6911,1280),(7039,1152),(7423,768),(7551,640),(7807,384)],[(4095,4096),(6143,2048),(7167,1024),(7679,512)],[(8191,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:SevenGram.compute (HuckelWidePack74.base rad:ℤ) d code preRows 8191 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 8191).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 8191 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (SevenGram.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 8191 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 14):(SevenLoss.balance (select k.val expectedTable) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 26→Fin 26→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 26) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 26) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤13
  · exact SevenLoss.certified A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end SevenPatch26
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch58
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,(-2))}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),(0,(-3),false),(0,(-2),false),(0,(-2),true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,(-3),false),(1,(-3),true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true),(2,(-3),false),(2,(-3),true),(2,(-2),true)]
def lidx:Fin 13→Fin 26:=![0,1,3,5,6,8,10,12,14,16,18,20,23]
def ridx:Fin 13→Fin 26:=![21,22,13,4,11,2,19,9,25,17,24,15,7]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[5,7],[3,4,5],[2,3],[11,12],[7,9,12],[4,6,7],[0,2,4],[1,2],[9,10,11],[6,8,9],[0,6],[0,1],[8,10]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2,4,6],[0,1,2],[0,1,2,3,4],[2,3,4,5],[0,2,3,4,5,6,7],[3,4,5,7],[0,4,6,7,8,9],[4,5,6,7,9,12],[6,8,9,10],[6,7,8,9,10,11,12],[8,9,10,11],[9,10,11,12],[7,9,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,11,6,0,6,0,10,0,0,0,0,0,0],[11,0,7,0,0,0,0,0,0,0,0,0,0],[6,7,0,2,6,0,0,0,0,0,0,0,0],[0,0,2,0,1,1,0,0,0,0,0,0,0],[6,0,6,1,0,1,5,5,0,0,0,0,0],[0,0,0,1,1,0,0,0,0,0,0,0,0],[10,0,0,0,5,0,0,5,9,9,0,0,0],[0,0,0,0,5,0,5,0,0,4,0,0,4],[0,0,0,0,0,0,9,0,0,9,12,0,0],[0,0,0,0,0,0,9,4,9,0,8,8,4],[0,0,0,0,0,0,0,0,12,8,0,8,0],[0,0,0,0,0,0,0,0,0,8,8,0,3],[0,0,0,0,0,0,0,4,0,4,0,3,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([3,2,3,2,3,2,3,3,2,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,9),(1,11),(14,15),(16,17),(18,19),(20,21),(23,24)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,13),(13,3),(3,4),(4,1),(1,2),(2,0)],[(12,13),(13,3),(3,4),(4,1)],[(12,13),(13,3),(3,4),(4,1),(1,2)],[(12,13),(13,3)],[(12,13),(13,3),(3,4)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7)],[(12,13),(13,10),(10,11),(11,8)],[(12,13),(13,10),(10,11),(11,8),(8,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,17),(17,14)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5),(5,15)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,17)],[(12,13),(13,10),(10,21),(21,18)],[(12,13),(13,10),(10,11),(11,8),(8,19)],[(12,22),(22,20)],[(12,13),(13,10),(10,21)],[(12,22)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16),(16,25),(25,23)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,17),(17,14),(14,24)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16),(16,25)]]
def paths (i:Fin 26):List (Fin 26×Fin 26):=pathList[i.val]?.getD []
def w (i j:Fin 13):List ℤ:=pathVec es lidx ridx A via i j
local instance (u v:ℤ×ℤ×Bool):Decidable (IsEdge H u v):=by unfold IsEdge;infer_instance
set_option maxHeartbeats 0 in
theorem hinj:Function.Injective (Sum.elim lsite rsite):=by decide +kernel
set_option maxHeartbeats 0 in
theorem hsites:Finset.univ.image (Sum.elim lsite rsite)=verts H:=by decide +kernel
theorem hLL:∀ i j,¬IsEdge H (lsite i) (lsite j):=by decide +kernel
theorem hRR:∀ i j,¬IsEdge H (rsite i) (rsite j):=by decide +kernel
theorem hLR:∀ i j,IsEdge H (lsite i) (rsite j)↔E i j:=by decide +kernel
theorem hRL:∀ i j,IsEdge H (rsite j) (lsite i)↔E i j:=by decide +kernel
theorem hcommon:∀ i j,i≠j→∀ x,(E x i∧E x j)↔A i j∧x=via i j:=by decide +kernel
theorem hopts:∀ i j,j∈opts i↔j=i∨A j i:=by decide +kernel
theorem hn:∀ i,(opts i).Nodup:=by decide +kernel
theorem hes:es.Nodup:=by decide +kernel
theorem ho:∀ e∈es,e.1<e.2:=by decide +kernel
theorem hsiteInj:Function.Injective sites:=by decide +kernel
theorem hvia:∀ i j,A j i→(((lidx (via j i),ridx i)∈es∨(ridx i,lidx (via j i))∈es∨treeEdge paths (lidx (via j i)) (ridx i))∧((ridx j,lidx (via j i))∈es∨(lidx (via j i),ridx j)∈es∨treeEdge paths (ridx j) (lidx (via j i)))):=by decide +kernel
theorem hvec:∀ i j,∀ x∈w i j,-1≤ x∧x≤1:=by decide +kernel
lemma deg_count:∀ i:Fin 13,(Finset.univ.filter (fun x:Fin 13=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(387421218,20412,387400806,2),(14880321,531441,14348880,2),(551150,19709,531441,2),(531440,(-27),531467,2)],[(387421218,20412,387400806,28),(14880321,531441,14348880,28),(551150,19683,531467,22),(531440,(-27),531467,26)],[(387952659,551853,387400806,2),(387951956,551124,387400832,2),(387421244,20438,387400806,2),(387421218,20412,387400806,144),(14900057,551124,14348933,2),(14900030,551124,14348906,2),(14900004,551124,14348880,2),(14880321,531441,14348880,146),(551879,20438,531441,2),(551150,19709,531441,92),(531440,(-27),531467,126)],[(402281127,14880348,387400779,2),(401770125,14368590,387401535,2),(387952659,551124,387401535,16),(387951956,551124,387400832,14),(387932246,531467,387400779,2),(387421245,20412,387400833,2),(387421244,20412,387400832,18),(387421218,20412,387400806,338),(387421191,20412,387400779,2),(386869366,(-531467),387400833,2),(373072311,(-14348178),387420489,2),(372520485,(-14880348),387400833,2),(14900057,551124,14348933,14),(14900030,551124,14348906,16),(14900004,551124,14348880,14),(14881050,532170,14348880,2),(14880321,531441,14348880,356),(14879592,530712,14348880,2),(551879,20412,531467,14),(551150,19709,531441,182),(532169,702,531467,2),(531440,(-27),531467,286),(530711,(-756),531467,2)],[(402301566,551124,401750442,2),(402300863,14880348,387420515,2),(402300836,551123,401749713,2),(402300810,551124,401749686,2),(402281127,14880348,387400779,12),(401770125,14349636,387420489,10),(387952659,551124,387401535,42),(387952658,551123,387401535,2),(387952632,551124,387401508,2),(387951956,19709,387932247,32),(387932246,(-1),387932247,10),(387421245,19710,387401535,10),(387421244,19709,387401535,50),(387421218,19683,387401535,366),(387421217,19682,387401535,2),(387421191,702,387420489,10),(386869366,(-531467),387400833,10),(373072311,(-14348178),387420489,10),(372520485,(-14880348),387400833,12),(14900786,20439,14880347,2),(14900759,551123,14349636,2),(14900733,551124,14349609,2),(14900057,19709,14880348,32),(14900030,19682,14880348,44),(14900004,19656,14880348,32),(14881050,702,14880348,10),(14880321,531441,14348880,412),(14879592,(-756),14880348,10),(551879,755,551124,32),(551150,19709,531441,172),(532169,755,531414,10),(531440,(-1),531441,306),(530711,(-703),531414,10)],[(402301566,729,402300837,8),(402300863,19709,402281154,6),(402300836,14368589,387932247,8),(402300810,531414,401769396,2),(402300810,19656,402281154,4),(402281856,14348880,387932976,2),(402281127,14880348,387400779,20),(401770151,14349662,387420489,2),(401770125,14369319,387400806,5),(401770125,20439,401749686,5),(401770098,729,401769369,2),(387952659,14900031,373052628,18),(387952659,551853,387400806,22),(387952658,20411,387932247,6),(387952632,532143,387420489,6),(387951956,26,387951930,26),(387932975,532143,387400832,2),(387932246,531467,387400779,14),(387421245,(-14329197),401750442,14),(387421244,729,387420515,46),(387421218,19683,387401535,166),(387421217,20412,387400805,8),(387421191,14368563,373052628,14),(386870095,14349636,372520459,2),(386869366,(-531467),387400833,14),(373072338,729,373071609,2),(373072337,20411,373051926,2),(373072311,19683,373052628,10),(372521214,(-14879618),387400832,2),(372520485,(-531414),373051899,20),(14900786,531467,14369319,6),(14900759,551826,14348933,8),(14900733,19656,14881077,6),(14900057,19709,14880348,28),(14900030,19656,14880374,48),(14900004,551123,14348881,6),(14900004,(-27),14900031,22),(14881050,531414,14349636,14),(14880321,531441,14348880,198),(14879592,531414,14348178,14),(551879,756,551123,26),(551150,19709,531441,68),(532169,755,531414,14),(531440,(-1),531441,130),(530711,(-703),531414,14)],[(402301566,551853,401749713,6),(402300863,19683,402281180,4),(402300836,14900031,387400805,8),(402300810,14900031,387400779,4),(402281856,14349609,387932247,4),(402281127,14880348,387400779,8),(401770151,19709,401750442,2),(401770125,14349609,387420516,2),(401770124,19682,401750442,2),(401770098,14369292,387400806,2),(387952659,729,387951930,10),(387952658,19656,387933002,4),(387952632,551123,387401509,4),(387951956,531441,387420515,4),(387932975,755,387932220,4),(387932246,(-703),387932949,4),(387421245,756,387420489,6),(387421244,20438,387400806,10),(387421218,20412,387400806,18),(387421218,729,387420489,4),(387421217,20385,387400832,6),(387421191,19656,387401535,6),(386870095,(-530685),387400780,4),(386869366,(-14880347),401749713,4),(373072338,730,373071608,2),(373072337,(-14329197),387401534,2),(373072311,(-14348204),387420515,2),(372521214,(-14348880),386870094,4),(372520485,27,372520458,8),(14900786,532170,14368616,4),(14900759,551123,14349636,4),(14900759,20412,14880347,4),(14900733,532143,14368590,4),(14900057,19683,14880374,8),(14900030,551124,14348906,16),(14900004,551853,14348151,4),(14900004,551097,14348907,4),(14881050,702,14880348,4),(14880321,(-27),14880348,26),(14879592,(-386870121),401749713,4),(551879,(-14329224),14881103,4),(551150,19683,531467,4),(551150,26,551124,4),(532169,(-386869392),387401561,4),(531440,26,531414,12),(530711,(-27),530738,4)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 216975 14 [(402301592,89190647831423765252275461136888992931729633810780887619403986016704),(402301566,(-267572149025881619096939097231953568500001038585232760544097275526016)),(402301565,178381090131710834686199463413210142210260453629152912551488592461506),(402301539,89190647831423765252275461136888992931729633810780887619403986016704),(402300863,(-178381501194457853844663636095064575568271404774451872924693289509312)),(402300837,535144914647067836827408470783346963048492574947953267936941400574848),(402300836,(-356762591326168688530863099508274717778531858403604785476181881970818)),(402300810,(-178381501194457853844663636095064575568271404774451872924693289509312)),(402281909,38704370817094174354990188635814115371717006321822176963327979135934717504),(402281883,38704816770333331947443971774374760535427716583314391349001074721802705026),(402281882,38704370817094174354990188635814115371717006321822176963327979135934717504),(402281856,(-178381090131710834686199463413210142210260453629152912551488592461506)),(402281180,38704638389243200236609285574911347325285506322860762196088523233210243520),(402281154,38705619490479981419896338068479159277722932844803297389489952732737676478),(402281153,38704638389243200236609285574911347325285506322860762196088523233210243520),(402281127,(-356763824515357002141209007370136820838232121318800355385452808113342)),(401770151,(-89190647831423765252275461136888992931729633810780887619403986016704)),(401770125,(-89191469958338687225918451277615408685032268741158732154036153015424)),(401770124,(-89190442300287069433924002276321149278530819818372024932084606444802)),(401770098,(-89190647831423765252275461136888992931729633810780887619403986016704)),(401769422,178381501194457853844663636095064575568271404774451872924693289509312),(401769396,178383145450182213336151550795357646471526880079220665726509304761472),(401769395,178381090131710834686199463413210142210260453629152912551488592461506),(401769369,178381501194457853844663636095064575568271404774451872924693289509312),(401750468,38704460007742005778755440911275252260709938051455987744215598539920734208),(401750442,77410257880339776961104257173666826042834487658161837073325324712797442814),(401750441,38704370817094174354990188635814115371717006321822176963327979135934717504),(401750416,38704460007742005778755440911275252260709938051455987744215598539920734208),(401750415,38704816770333331947443971774374760535427716583314391349001074721802705026),(401749739,38704727580507626964973171380648803654104486542992350464722991384045783040),(401749713,77411684947969791370377136087690222549705787987050729287625611793201567682),(401749712,38704638389243200236609285574911347325285506322860762196088523233210243520),(401749687,38704727580507626964973171380648803654104486542992350464722991384045783040),(401749686,38705441108978786962042493404843064213147364573398522937617028039448167166),(387952685,89191675489475383044269910138183252338231082733567594841355532587326),(387952659,(-445956322134115450225085097028605474378029367587240133492558126858110)),(387952658,(-178381501194457853844663636095064575568271404774451872924693289509312)),(387952632,(-178381501194457853844663636095064575568271404774451872924693289509312)),(387951956,(-178383556512929232494615723477212079829537831224519626099714001809278)),(387951930,891913671933386952897221186185578042288449207899206301122918661264830),(387951929,356763413452609982982744834688282387480221170173501395012248111065536),(387951903,356763413452609982982744834688282387480221170173501395012248111065536),(387933002,38704816770333331947443971774374760535427716583314391349001074721802705026),(387932976,38705619490479981419896338068479159277722932844803297389489952732737676478),(387932975,(-178381090131710834686199463413210142210260453629152912551488592461506)),(387932949,356762591326168688530863099508274717778531858403604785476181881970818),(387932273,38705084345565334352059510660008375930759884352228349436222015791337101630),(387932247,38706778984933304791497672992413195463932200782180879644995557913458726720),(387932246,(-178382323320899148296545371275072245269960716544348482460759518604030)),(387932220,713528471159997069322024194260559042878030406172472894036655402384126),(387421245,(-267572765621186217730469373551393394548491536362720507392844125048832)),(387421244,(-445956938729420048858615373348045300426519865364727880341304976380926)),(387421218,(-981111924474177537630644557910323673933509286442681989855046353886466)),(387421217,(-267572149025881619096939097231953568500001038585232760544097275526016)),(387421191,(-267572765621186217730469373551393394548491536362720507392844125048832)),(387420516,535146147839097921025478822985486797608069689628124411575895883780096),(387420515,891914905125417037095291538387717876848026322579377444761873144470078),(387420489,1962226109830170013301615398383789062769562716139525031722854183253698),(387420488,535144914647067836827408470783346963048492574947953267936941400574848),(387420462,535146147839097921025478822985486797608069689628124411575895883780096),(387401562,38705619490479981419896338068479159277722932844803297389489952732737676478),(387401561,77410257880339776961104257173666826042834487658161837073325324712797442814),(387401536,38704816770333331947443971774374760535427716583314391349001074721802705026),(387401535,232237730605478453711706610458458726238985674545212582381233570434355217476),(387401534,38704816770333331947443971774374760535427716583314391349001074721802705026),(387401509,77410257880339776961104257173666826042834487658161837073325324712797442814),(387401508,38705619490479981419896338068479159277722932844803297389489952732737676478),(387400833,38706600601376791862265178376689718251852371244349655125369458199456917442),(387400832,77410793035119984424718690748239216979333201227154599977934024940769397570),(387400807,38705084345565334352059510660008375930759884352228349436222015791337101630),(387400806,232243438966022368344766804461611587721609015841103219175375812839787506624),(387400805,38705084345565334352059510660008375930759884352228349436222015791337101630),(387400780,77410793035119984424718690748239216979333201227154599977934024940769397570),(387400779,38706600601376791862265178376689718251852371244349655125369458199456917442),(386870121,356762591326168688530863099508274717778531858403604785476181881970818),(386870095,(-178381090131710834686199463413210142210260453629152912551488592461506)),(386870094,38705619490479981419896338068479159277722932844803297389489952732737676478),(386870068,38704816770333331947443971774374760535427716583314391349001074721802705026),(386869392,713528471159997069322024194260559042878030406172472894036655402384126),(386869366,(-178382323320899148296545371275072245269960716544348482460759518604030)),(386869365,38706778984933304791497672992413195463932200782180879644995557913458726720),(386869339,38705084345565334352059510660008375930759884352228349436222015791337101630),(373072338,(-89190647831423765252275461136888992931729633810780887619403986016704)),(373072337,(-89190647831423765252275461136888992931729633810780887619403986016704)),(373072311,(-89191469958338687225918451277615408685032268741158732154036153015424)),(373071609,178381501194457853844663636095064575568271404774451872924693289509312),(373071608,178381501194457853844663636095064575568271404774451872924693289509312),(373071582,178383145450182213336151550795357646471526880079220665726509304761472),(373052655,38704816770333331947443971774374760535427716583314391349001074721802705026),(373052654,38704460007742005778755440911275252260709938051455987744215598539920734208),(373052629,38704370817094174354990188635814115371717006321822176963327979135934717504),(373052628,77410257880339776961104257173666826042834487658161837073325324712797442814),(373052602,38704460007742005778755440911275252260709938051455987744215598539920734208),(373051926,38705441108978786962042493404843064213147364573398522937617028039448167166),(373051925,38704727580507626964973171380648803654104486542992350464722991384045783040),(373051900,38704638389243200236609285574911347325285506322860762196088523233210243520),(373051899,77411684947969791370377136087690222549705787987050729287625611793201567682),(373051873,38704727580507626964973171380648803654104486542992350464722991384045783040),(372521214,(-178381090131710834686199463413210142210260453629152912551488592461506)),(372521188,38704370817094174354990188635814115371717006321822176963327979135934717504),(372521187,38704816770333331947443971774374760535427716583314391349001074721802705026),(372521161,38704370817094174354990188635814115371717006321822176963327979135934717504),(372520485,(-356763824515357002141209007370136820838232121318800355385452808113342)),(372520459,38704638389243200236609285574911347325285506322860762196088523233210243520),(372520458,38705619490479981419896338068479159277722932844803297389489952732737676478),(372520432,38704638389243200236609285574911347325285506322860762196088523233210243520),(14900786,(-178381501194457853844663636095064575568271404774451872924693289509312)),(14900760,535144914647067836827408470783346963048492574947953267936941400574848),(14900759,(-356762591326168688530863099508274717778531858403604785476181881970818)),(14900733,(-178381501194457853844663636095064575568271404774451872924693289509312)),(14900057,(-356764646644640067180815186890422222039798284853672538651202594270784)),(14900031,1070294762065097787583420649598788184498709661528359213674407253726336),(14900030,(-713528471159997069322024194260559042878030406172472894036655402384126)),(14900004,(-356764646644640067180815186890422222039798284853672538651202594270784)),(14881103,38704638389243200236609285574911347325285506322860762196088523233210243520),(14881077,38705084345565334352059510660008375930759884352228349436222015791337101630),(14881076,38704638389243200236609285574911347325285506322860762196088523233210243520),(14881050,(-178382323320899148296545371275072245269960716544348482460759518604030)),(14880374,116115877373902744850202279969669836112886714036716074232176319952212030592),(14880348,116119088287169053023252407829904522638504622158365254306342627145056470468),(14880347,116115877373902744850202279969669836112886714036716074232176319952212030592),(14880321,(-1159496097583832252415505202483993128848818348084469286591729978121668)),(14879645,38704638389243200236609285574911347325285506322860762196088523233210243520),(14879619,38705084345565334352059510660008375930759884352228349436222015791337101630),(14879618,38704638389243200236609285574911347325285506322860762196088523233210243520),(14879592,(-178382323320899148296545371275072245269960716544348482460759518604030)),(14369345,178381501194457853844663636095064575568271404774451872924693289509312),(14369319,178383145450182213336151550795357646471526880079220665726509304761472),(14369318,178381090131710834686199463413210142210260453629152912551488592461506),(14369292,178381501194457853844663636095064575568271404774451872924693289509312),(14368616,356764646644640067180815186890422222039798284853672538651202594270784),(14368590,356767935171244936711833122638551594274005691929463081896297836843904),(14368589,356763824515357002141209007370136820838232121318800355385452808113342),(14368563,356764646644640067180815186890422222039798284853672538651202594270784),(14349662,38704905962008821422827016044284898718680054814397124916595916077335292352),(14349636,77411149803055144302540308679219439202742739494475781334357674851800992834),(14349635,38704816770333331947443971774374760535427716583314391349001074721802705026),(14349610,38704905962008821422827016044284898718680054814397124916595916077335292352),(14349609,38705262727888655251207807205379651003005154312944893784704476550855705660),(14348933,116116769292301933692352448677346396340631112762164398552703988630055464064),(14348907,232240674017710546549453626786727171409133177884258815569893691417111031612),(14348906,116116501712548199864800801600138139790606362026800205820792273269857492732),(14348881,116116769292301933692352448677346396340631112762164398552703988630055464064),(14348880,116119088291690777341753860964936036720363079235791687011706485584859067208),(14348204,38704905962008821422827016044284898718680054814397124916595916077335292352),(14348178,77411149803055144302540308679219439202742739494475781334357674851800992834),(14348177,38704816770333331947443971774374760535427716583314391349001074721802705026),(14348152,38704905962008821422827016044284898718680054814397124916595916077335292352),(14348151,38705262727888655251207807205379651003005154312944893784704476550855705660),(14329224,356767935171244936711833122638551594274005691929463081896297836843904),(14329198,356764646644640067180815186890422222039798284853672538651202594270784),(14329197,356764646644640067180815186890422222039798284853672538651202594270784),(14328495,178383145450182213336151550795357646471526880079220665726509304761472),(14328469,178381501194457853844663636095064575568271404774451872924693289509312),(14328468,178381501194457853844663636095064575568271404774451872924693289509312),(551879,(-178383556512929232494615723477212079829537831224519626099714001809278)),(551853,891913671933386952897221186185578042288449207899206301122918661264830),(551852,356763413452609982982744834688282387480221170173501395012248111065536),(551826,356763413452609982982744834688282387480221170173501395012248111065536),(551150,(-356768757300528001751439302158836995475571855464335265162047623001346)),(551124,1783835565202231287452915150319401119305680353571296084425137849007810),(551123,713530115420457720402605462708365962458911376674686675023204659455552),(551097,713530115420457720402605462708365962458911376674686675023204659455552),(532196,38705084345565334352059510660008375930759884352228349436222015791337101630),(532170,38705887071261371404544775771227009885889912332972980438694434994797461890),(532169,(-178382323320899148296545371275072245269960716544348482460759518604030)),(532143,356765057707387086339279359572276655397809235998971499024407291318590),(531467,116117215265477761684665948952128428033087035767696179749086624263416241348),(531441,116122745205263557332336780346872951661070568109080274313957295594864058944),(531440,(-535156013398072811700635125029816150810549988317880102397721671000388)),(531414,2318994867119330899959152558126297873509396200855753638638515001006404),(530738,38705084345565334352059510660008375930759884352228349436222015791337101630),(530712,38705887071261371404544775771227009885889912332972980438694434994797461890),(530711,(-178382323320899148296545371275072245269960716544348482460759518604030)),(530685,356765057707387086339279359572276655397809235998971499024407291318590),(20439,535146147839097921025478822985486797608069689628124411575895883780096),(20438,891914905125417037095291538387717876848026322579377444761873144470078),(20412,1962226109830170013301615398383789062769562716139525031722854183253698),(20411,535144914647067836827408470783346963048492574947953267936941400574848),(20385,535146147839097921025478822985486797608069689628124411575895883780096),(19710,1070297228460525071073463496419396038353602261636808159198703025385472),(19709,1783838031597658570942957997140008973160572953679745029949433620666946),(19683,3924470306746119502903372093161085885335477169849779559335647423108286),(19682,1070294762065097787583420649598788184498709661528359213674407253726336),(19656,1070297228460525071073463496419396038353602261636808159198703025385472),(756,38706422219875597404411333713053623187276802972944880673496533506167408130),(755,77411684950025109841755786039777604697210049253477179355378786813913867648),(730,38705619490479981419896338068479159277722932844803297389489952732737676478),(729,232242368669204984775600571088874606785920255865015240748408963411821480322),(728,38705619490479981419896338068479159277722932844803297389489952732737676478),(703,77411684950025109841755786039777604697210049253477179355378786813913867648),(702,38706422219875597404411333713053623187276802972944880673496533506167408130),(27,116123993897558412741488658989228462181259426003953271044986904121781428284),(26,232239425320893956401904227247189270253018510011615620532239470669760441792),(1,116119088287169053023252407829904522638504622158365254306342627145056470468),(0,348377378158081140935191801984053946493800220277132925687478180877743350074)]
def codeData:List (List ℤ):=[[0,14348907,0,0,0,0,(-531441),0,0,0,0,0,0],[(-14348907),0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,(-27),0,0,0,0,0,0,0,0],[0,0,0,27,0,27,0,0,0,0,0,0,0],[0,0,0,0,(-27),0,0,(-1),0,0,0,0,0],[531441,0,0,0,0,0,0,0,0,(-19683),0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,(-19683),(-387420489),0,0],[0,0,0,0,0,0,19683,0,19683,0,0,(-729),0],[0,0,0,0,0,0,0,0,387420489,0,0,(-729),0],[0,0,0,0,0,0,0,0,0,729,729,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2,4,6]),8191),((1,[0,1,2]),8191),((2,[0,1,2,3,4]),8191),((3,[2,3,4,5]),8189),((4,[0,2,3,4,5,6,7]),8189),((5,[3,4,5,7]),8185),((6,[0,4,6,7,8,9]),8177),((7,[4,5,6,7,9,12]),8176),((8,[6,8,9,10]),8128),((9,[6,7,8,9,10,11,12]),8128),((10,[8,9,10,11]),8064),((11,[9,10,11,12]),7808),((12,[7,9,11,12]),6784)]
theorem hcode:∀ i j,code i j=HuckelWidePack74.signedPack 13 (w i j):=by decide +kernel
theorem hrows:preRows=HuckelBitEnum70.decorate (HuckelAssignmentPerm68.rows 13 opts):=by decide +kernel
theorem hreq:(8191:ℕ)=HuckelBitEnum70.mask (List.finRange 13):=by decide +kernel
def rad:ℕ:=7^13*(1+3)^13
theorem hDegBound:∀ i,d i≤3:=by decide +kernel
theorem hRowsLen:preRows.length=13:=by decide +kernel
theorem hOptsBound:∀ p∈preRows,p.1.2.length≤7:=by decide +kernel
theorem hExpectedLen:allLen 14 expectedTable:=by unfold allLen; decide +kernel
theorem hExpectedBound:bounded rad expectedTable:=by unfold bounded; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187),(16,8175),(64,8127)],[(3,8188),(5,8186),(6,8185),(17,8174),(18,8173),(20,8171),(65,8126),(66,8125),(68,8123)],[(7,8184),(11,8180),(13,8178),(14,8177),(19,8172),(21,8170),(22,8169),(25,8166),(26,8165),(28,8163),(67,8124),(69,8122),(70,8121),(73,8118),(74,8117),(76,8115),(81,8110),(82,8109),(84,8107)],[(15,8176),(23,8168),(27,8164),(30,8161),(39,8152),(43,8148),(46,8145),(51,8140),(54,8137),(58,8133),(71,8120),(75,8116),(78,8113),(83,8108),(86,8105),(90,8101),(99,8092),(102,8089),(106,8085),(114,8077)],[(31,8160),(47,8144),(55,8136),(59,8132),(62,8129),(79,8112),(87,8104),(91,8100),(94,8097),(103,8088),(107,8084),(110,8081),(115,8076),(118,8073),(122,8069),(143,8048),(151,8040),(155,8036),(158,8033),(167,8024),(171,8020),(174,8017),(179,8012),(182,8009),(186,8005),(199,7992),(203,7988),(206,7985),(211,7980),(214,7977),(218,7973),(227,7964),(230,7961),(234,7957),(242,7949)],[(63,8128),(95,8096),(111,8080),(119,8072),(126,8065),(159,8032),(175,8016),(183,8008),(190,8001),(207,7984),(215,7976),(222,7969),(231,7960),(238,7953),(246,7945)],[(127,8064),(191,8000),(223,7968),(239,7952),(254,7937),(319,7872),(351,7840),(367,7824),(382,7809),(415,7776),(431,7760),(446,7745),(463,7728),(478,7713),(494,7697),(575,7616),(607,7584),(623,7568),(638,7553),(671,7520),(687,7504),(702,7489),(719,7472),(734,7457),(750,7441)],[(255,7936),(383,7808),(447,7744),(479,7712),(495,7696),(639,7552),(703,7488),(735,7456),(751,7440),(831,7360),(863,7328),(879,7312),(927,7264),(943,7248),(975,7216),(4223,3968),(4287,3904),(4319,3872),(4335,3856),(4415,3776),(4447,3744),(4463,3728),(4511,3680),(4527,3664),(4559,3632),(4671,3520),(4703,3488),(4719,3472),(4767,3424),(4783,3408),(4815,3376)],[(511,7680),(767,7424),(895,7296),(959,7232),(1279,6912),(1407,6784),(1471,6720),(1663,6528),(1727,6464),(1855,6336),(4351,3840),(4479,3712),(4543,3648),(4735,3456),(4799,3392),(4927,3264),(5247,2944),(5311,2880),(5439,2752),(5695,2496)],[(1023,7168),(1535,6656),(1791,6400),(1919,6272),(1983,6208),(2559,5632),(2815,5376),(2943,5248),(3007,5184),(3327,4864),(3455,4736),(3519,4672),(3711,4480),(3775,4416),(3903,4288),(4607,3584),(4863,3328),(4991,3200),(5055,3136),(5375,2816),(5503,2688),(5567,2624),(5759,2432),(5823,2368),(5951,2240),(6399,1792),(6527,1664),(6591,1600),(6783,1408),(6847,1344),(6975,1216),(7295,896),(7359,832),(7487,704),(7743,448)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(3967,4224),(5119,3072),(5631,2560),(5887,2304),(6015,2176),(6655,1536),(6911,1280),(7039,1152),(7423,768),(7551,640),(7807,384)],[(4095,4096),(6143,2048),(7167,1024),(7679,512),(8063,128)],[(8191,0)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hCompute:SevenGram.compute (HuckelWidePack74.base rad:ℤ) d code preRows 8191 plan=
    some (encTable (HuckelWidePack74.base rad:ℤ) expectedTable):=by decide +kernel
theorem hFast:(fast d code preRows 8191).Perm expectedTable:=by
  exact HuckelGramMemoCert105.certified_perm d code preRows 8191 7 3 hDegBound hRowsLen hOptsBound expectedTable hExpectedLen hExpectedBound
    (SevenGram.compute_perm _ _ _ _ _ _ _ hCompute)
theorem hTab:(packedPoly d opts es w).Perm expectedTable:=by
  rw [packed_eq d opts es w code preRows 8191 hcode hrows hreq]
  exact hFast
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hRcheck (k:Fin 14):(SevenLoss.balance (select k.val expectedTable) (as k.val)).all (fun p=>decide (0≤ p.2))=true:=by fin_cases k <;> decide +kernel
theorem energy (θ:ℤ×ℤ×Bool→ℤ×ℤ×Bool→ℝ) (hs:∀ u v,θ v u= -θ u v):traceAbs (hamiltonian H θ)≤ traceAbs (hamiltonian H fun _ _=>0):=by
  let θg:=ambientGauge sites paths θ
  have hsg:∀ u v,θg v u= -θg u v:=ambient_gauge_skew sites paths θ hs
  let θ':Fin 26→Fin 26→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 26) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 26) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
      (u,v)∈es∨(v,u)∈es∨θ' u v=0:=by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hz u v h))
  rw [←ambient_energy H sites paths θ]
  change traceAbs (hamiltonian H θg)≤_
  rw [energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL θg hsg,energy_eq_block H lsite rsite hsites hinj E hLL hRR hLR hRL _ (by simp)]
  apply energy_of_gram_loss E A via hcommon
  intro k
  rw [deg_eq]
  by_cases hk:k≤13
  · exact SevenLoss.certified A opts hopts hn d θ' es w (pathVec_len es lidx ridx A via) hvec _
      (pathVec_phase_zero θ' hs' es hes ho lidx ridx A via (fun i j h=>⟨conv _ _ (hvia i j h).1,conv _ _ (hvia i j h).2⟩)) (diag_z θ' lidx ridx A via) k
      expectedTable hTab (as k) (hA ⟨k,by omega⟩) (fun p hp=>of_decide_eq_true (List.all_eq_true.mp (hRcheck ⟨k,by omega⟩) p hp))
  · rw [lossCoeff_above _ _ _ _ (by simpa using Nat.lt_of_not_ge hk)]
end SevenPatch58
end

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy HuckelPureIso74
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro H hb h7 hc hd _ _ hp θ hs _
  obtain ⟨j,e,ha,he⟩ := SevenCell.exhaust H hb h7 hp
  have hn : (verts (SevenCell.S7 j)).card = 26 := by
    rw [← SevenCell.verts_card e, he]
    exact hc
  have hf : 2 ≤ SevenCell.four (SevenCell.S7 j) := by
    rw [← SevenCell.four_map e ha, he]
    exact hd
  have hz : ZeroFlux (SevenCell.S7 j) := by
    rcases SevenCell.branched j hn hf with rfl | rfl | rfl | rfl | rfl
    · exact SevenPatch4.energy
    · exact SevenPatch13.energy
    · exact SevenPatch23.energy
    · exact SevenPatch26.energy
    · exact SevenPatch58.energy
  rw [← he]
  exact zeroFlux_map e _ hz θ hs
