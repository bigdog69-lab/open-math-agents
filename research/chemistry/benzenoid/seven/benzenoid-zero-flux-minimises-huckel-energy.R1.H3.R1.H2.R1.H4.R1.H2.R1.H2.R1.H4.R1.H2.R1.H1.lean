import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1
-- Credit: @bigdog69-lab
-- H1 := ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 7 → (verts H).card ≤ 25 →     (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →     (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧       (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧       ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →     (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧       2 ≤ (cellsOf u ∩ cellsOf v).card) →     ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,       (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →       traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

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

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391768
-- Adapted block and gauge arguments, with new seven-cell certificates.
noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch11
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)}
def sites:Fin 25→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),((-1),3,false),((-1),3,true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(0,3,true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,false),(1,1,true),(1,2,true)]
def lidx:Fin 13→Fin 25:=![2,4,6,8,10,12,14,16,17,19,21,23,24]
def ridx:Fin 12→Fin 25:=![0,1,3,5,7,9,11,13,15,18,20,22]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 12):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 12)):=[[0,1],[1,2],[2,3],[3,4],[0,5],[1,5,6],[2,6,7],[3,7,8],[4,8],[5,9],[6,9,10],[7,10,11],[8,11]]
def E (i:Fin 13) (j:Fin 12):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 12):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 12)):=[[0,1,5],[0,1,2,5,6],[1,2,3,6,7],[2,3,4,7,8],[3,4,8],[0,1,5,6,9],[1,2,5,6,7,9,10],[2,3,6,7,8,10,11],[3,4,7,8,11],[5,6,9,10],[6,7,9,10,11],[7,8,10,11]]
def opts (i:Fin 12):List (Fin 12):=go[i.val]?.getD []
def A (i j:Fin 12):Prop:=i≠j∧j∈opts i
instance (i j:Fin 12):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,0,0,0,0,4,0,0,0,0,0,0],[0,0,1,0,0,5,5,0,0,0,0,0],[0,1,0,2,0,0,6,6,0,0,0,0],[0,0,2,0,3,0,0,7,7,0,0,0],[0,0,0,3,0,0,0,0,8,0,0,0],[4,5,0,0,0,0,5,0,0,9,0,0],[0,5,6,0,0,5,0,6,0,10,10,0],[0,0,6,7,0,0,6,0,7,0,11,11],[0,0,0,7,8,0,0,7,0,0,0,12],[0,0,0,0,0,9,10,0,0,0,10,0],[0,0,0,0,0,0,10,11,0,10,0,11],[0,0,0,0,0,0,0,11,12,0,11,0]]
def via (i j:Fin 12):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 12):ℕ:=([2,3,3,3,2,3,3,3,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 25×Fin 25):=[(0,10),(3,14),(5,16),(7,17),(18,21),(20,23),(22,24)]
def pathList:List (List (Fin 25×Fin 25)) :=[[(12,1),(1,2),(2,0)],[(12,1)],[(12,1),(1,2)],[(12,1),(1,4),(4,3)],[(12,1),(1,4)],[(12,1),(1,4),(4,3),(3,6),(6,5)],[(12,1),(1,4),(4,3),(3,6)],[(12,1),(1,4),(4,3),(3,6),(6,5),(5,8),(8,7)],[(12,1),(1,4),(4,3),(3,6),(6,5),(5,8)],[(12,9)],[(12,9),(9,10)],[(12,11)],[],[(12,11),(11,14),(14,13)],[(12,11),(11,14)],[(12,11),(11,14),(14,13),(13,16),(16,15)],[(12,11),(11,14),(14,13),(13,16)],[(12,11),(11,14),(14,13),(13,16),(16,15),(15,17)],[(12,9),(9,19),(19,18)],[(12,9),(9,19)],[(12,11),(11,21),(21,20)],[(12,11),(11,21)],[(12,11),(11,14),(14,13),(13,23),(23,22)],[(12,11),(11,14),(14,13),(13,23)],[(12,11),(11,14),(14,13),(13,16),(16,15),(15,24)]]
def paths (i:Fin 25):List (Fin 25×Fin 25):=pathList[i.val]?.getD []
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
lemma deg_count:∀ i:Fin 12,(Finset.univ.filter (fun x:Fin 13=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(253905650,9765625,244140025,2),(244125025,(-15600),244140625,2),(10156225,390625,9765600,2),(9765000,(-625),9765625,2),(390601,(-25),390626,2)],[(253905650,9765625,244140025,22),(244125025,(-15600),244140625,26),(10156225,390625,9765600,22),(9765000,(-600),9765600,20),(390601,(-25),390626,26)],[(254296850,10156250,244140600,2),(254296275,10156250,244140025,2),(254296250,10156250,244140000,2),(253905650,9765625,244140025,86),(253890625,9750625,244140000,2),(244125025,(-15600),244140625,120),(244125000,(-15625),244140625,2),(10156225,390625,9765600,86),(10155626,390025,9765601,2),(9765001,(-391225),10156226,2),(9765000,(-625),9765625,74),(9750000,(-244140650),253890650,2),(390601,(-25),390626,120),(390001,(-625),390626,2)],[(254296850,10156250,244140600,12),(254296275,390025,253906250,12),(254296250,10155625,244140625,12),(253905651,(-599),253906250,2),(253905650,(-600),253906250,146),(253905649,(-601),253906250,2),(253890625,(-625),253891250,14),(244531226,390626,244140600,2),(244515650,390025,244125625,2),(244125026,(-15600),244140626,2),(244125025,(-15600),244140625,238),(244125024,(-15600),244140624,2),(244125000,(-15600),244140600,14),(243750024,(-390600),244140624,2),(243734400,(-405625),244140025,2),(10171225,405625,9765600,2),(10156225,(-25),10156250,146),(10155626,(-625),10156251,14),(10141225,(-15025),10156250,2),(9765001,(-625),9765626,12),(9765000,(-625),9765625,124),(9750000,(-625),9750625,12),(405601,(-24),405625,2),(390601,(-25),390626,238),(390001,(-625),390626,14),(375601,(-15025),390626,2)],[(254296850,390600,253906250,22),(254296276,10156251,244140025,2),(254296275,10156250,244140025,22),(254296250,(-625),254296875,24),(254281850,390600,253891250,2),(254281251,(-24),254281275,2),(253905651,9765626,244140025,6),(253905650,(-600),253906250,102),(253905649,9765025,244140624,6),(253890626,(-24),253890650,2),(253890625,(-625),253891250,32),(244531226,(-24),244531250,8),(244530626,(-625),244531251,2),(244515650,375625,244140025,8),(244515625,(-625),244516250,2),(244125026,(-15600),244140626,8),(244125025,(-15600),244140625,192),(244125024,(-15001),244140025,8),(244125001,(-625),244125626,2),(244125000,(-625),244125625,30),(243750024,24,243750000,8),(243734400,(-391225),244125625,8),(10171225,390600,9780625,6),(10156225,(-25),10156250,102),(10155626,(-600),10156226,32),(10141225,(-25),10141250,6),(10140626,(-15600),10156226,2),(9765001,(-24),9765025,22),(9765000,(-25),9765025,92),(9750001,(-406225),10156226,2),(9750000,(-15600),9765600,22),(405601,(-24),405625,8),(390601,(-25),390626,192),(390001,(-599),390600,30),(375601,(-24),375625,8),(375001,(-625),375626,2)],[(254296850,9765600,244531250,12),(254296276,405626,253890650,4),(254296275,10155625,244140650,12),(254296250,10155650,244140600,16),(254281850,(-25),254281875,4),(254281251,375626,253905625,8),(253905651,(-599),253906250,4),(253905650,9765025,244140625,20),(253905649,9765024,244140625,4),(253890626,(-405625),254296251,4),(253890626,(-15599),253906225,2),(253890625,9750025,244140600,18),(253890625,(-15625),253906250,8),(244531226,(-9765625),254296851,3),(244531226,(-24),244531250,3),(244530626,390600,244140026,4),(244516226,(-14999),244531225,2),(244515651,(-9780600),254296251,2),(244515650,390026,244125624,6),(244515625,375600,244140025,1),(244515625,(-15000),244530625,3),(244125026,(-15600),244140626,4),(244125025,(-15000),244140025,50),(244125024,(-391226),244516250,3),(244125024,(-14976),244140000,1),(244125001,(-599),244125600,6),(244125000,(-15000),244140000,20),(243750024,24,243750000,6),(243735024,24,243735000,2),(243734400,(-15625),243750025,6),(243734399,(-10156251),253890650,2),(10171225,(-25),10171250,4),(10156225,(-25),10156250,20),(10155626,(-625),10156251,26),(10141225,375625,9765600,1),(10141225,375600,9765625,3),(10140626,(-244140624),254281250,6),(9765001,(-600),9765601,14),(9765000,(-15625),9780625,21),(9765000,(-25),9765025,3),(9750001,(-15600),9765601,4),(9750000,(-244140650),253890650,14),(405601,(-9750625),10156226,4),(390601,(-24),390625,50),(390001,(-625),390626,20),(375601,(-244140649),244516250,4),(375001,(-15599),390600,6)],[(254281251,(-15625),254296876,2),(254281251,(-15624),254296875,2),(254281251,(-624),254281875,2),(253890626,(-24),253890650,4),(253890625,(-625),253891250,4),(244125025,(-15600),244140625,2),(244125001,(-625),244125626,2),(244125000,(-10156250),254281250,2),(10155626,(-624),10156250,4),(10140626,(-15625),10156251,4),(9765001,(-244140624),253905625,2),(9765000,(-244140626),253905626,2),(9750001,(-24),9750025,2),(9750000,(-625),9750625,2),(390601,(-253906250),254296851,2),(390001,(-9750624),10140625,2),(375001,(-9780624),10155625,2)]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 13):∀ a∈as k.val,SevenLoss.splitOK 12 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 138703 13 [(254296876,1661509732474748981921411837470447722807251465088619245962316251070),(254296875,2492294545844569179807421080227045383274503437745108165630310411520),(254296851,1246131550686791667355407215369972910352542745575593363636056461312),(254296850,(-8984123000934292829323674515283639202246237223227524949898880)),(254296276,(-2994693273224649662707793021772488716471720123483757683887870)),(254296275,(-8984123000934292829323674515283639202246237223227524949898880)),(254296251,830757860936045368288968390886585172948264529073236994390350010110),(254296250,(-11978816274158942492031467537056127918717957346711282633786750)),(254281876,830748876845430388982780738790840777370270464295258767814282353090),(254281875,1661509732474748981921411837470447722807251465088619245962316251070),(254281851,415375187094684089916341914307453039965992247792902398568575901888),(254281850,(-2994693273224649662707793021772488716471720123483757683887870)),(254281276,415375187094684089916341914307453039965992247792902398568575901888),(254281275,1246131550686791667355407215369972910352542745575593363636056461312),(254281251,(-1246127058633387703548785360891315589824979183808284650140542142848)),(254281250,830757860936045368288968390886585172948264529073236994390350010110),(253906251,1661515721904476691564578453351941233957737239605718989729582262080),(253906250,4569264815319295207887583162878305470214276885761044363864180149442),(253906249,1661515721904476691564578453351941233957737239605718989729582262080),(253906226,1246131550686791667355407215369972910352542745575593363636056461312),(253906225,1246154011034776578159184541182557189282758445932291574469304051328),(253905651,(-2994704068530006862236509700850600561121337731259060699881280)),(253905650,(-14973714659119341242368297272138080112329382997079924584158210)),(253905649,(-2994704068530006862236509700850600561121337731259060699881280)),(253905626,830754866242772143639305683093563400459548057353113510632666122240),(253905625,830769839817091553950013303200588865677563951902165948375778250560),(253891251,830751871538703613632443446583862549858986936015382251571966240960),(253891250,2907678717062254204016592318209013706879697931775233791723836212288),(253891249,830751871538703613632443446583862549858986936015382251571966240960),(253891226,415375187094684089916341914307453039965992247792902398568575901888),(253891225,415382673841361278372626476579132132982272281280334595821774108222),(253890651,415376684444019523716101532276409509892994688222479853003390339072),(253890650,2076910374643077162277835456962277702253384066417588340070705872704),(253890649,415376684444019523716101532276409509892994688222479853003390339072),(253890626,(-830751871538703613632443446583862549858986936015382251571966240960)),(253890625,(-830766845059046302581797714561100456587466775310460221915299908990)),(244531251,10481483131673449788470360150831678049336284408457262780329474),(244531250,22460477529314477112545286151873680467485573035077711703626496),(244531226,(-4492053403963806621854478657320527563561767308713495514318464)),(244531225,8984123000934292829323674515283639202246237223227524949898880),(244530651,2994693273224649662707793021772488716471720123483757683887870),(244530650,8984123000934292829323674515283639202246237223227524949898880),(244530626,(-2994693273224649662707793021772488716471720123483757683887870)),(244530625,5989397341754656524944302722623089277593057854742818383769150),(244516251,4492037211015499565797617087075050430503010669513080553338556),(244516250,10481483131673449788470360150831678049336284408457262780329474),(244516226,(-1497343937790849903089824065302561714031290546029322869450686)),(244516225,2994693273224649662707793021772488716471720123483757683887870),(244515651,(-1497343937790849903089824065302561714031290546029322869450686)),(244515650,(-4492053403963806621854478657320527563561767308713495514318464)),(244515626,1497343937790849903089824065302561714031290546029322869450686),(244515625,(-2994693273224649662707793021772488716471720123483757683887870)),(244140650,1246171979410322850418178408005155351311414723623074896397659885568),(244140649,1246140534809792601648236539044488193991744991812816591161006360192),(244140626,1661548663902921452545776764266461252328657057960497791688883698432),(244140625,6231018620658421248275589751177166773991709787438858971690567781884),(244140624,1661548663902921452545776764266461252328657057960497791688883698432),(244140601,1246140534809792601648236539044488193991744991812816591161006360192),(244140600,1246171979410322850418178408005155351311414723623074896397659885568),(244140026,5989429727709643166615881493511150485774517099743767266011010),(244140025,830823745213614950414047247174261711369214807891290396854701148290),(244140024,5989429727709643166615881493511150485774517099743767266011010),(244140001,830757860936045368288968390886585172948264529073236994390350010110),(244140000,830778823940092488242842626875104149316766198139389175900728149440),(244125650,415388663271088988015793092460625644132758055797434339589040119232),(244125649,415378181787957314566004622100474812454708719513025882326259789758),(244125626,830766845075239250888853771422670702064599834067099422330260888898),(244125625,3738548880682819016957474450039219585150633852611089308124370984836),(244125624,830766845075239250888853771422670702064599834067099422330260888898),(244125601,415378181787957314566004622100474812454708719513025882326259789758),(244125600,415388663271088988015793092460625644132758055797434339589040119232),(244125026,(-2994709466172956718764654592017965849530476762684172644867778)),(244125025,(-415411123867367108945341428578662110011084365441992727522276941762)),(244125024,(-2994709466172956718764654592017965849530476762684172644867778)),(244125001,(-415378181787957314566004622100474812454708719513025882326259789758)),(244125000,(-415388663271088988015793092460625644132758055797434339589040119232)),(243750025,8984123000934292829323674515283639202246237223227524949898880),(243750024,(-4492053403963806621854478657320527563561767308713495514318464)),(243750000,22460477529314477112545286151873680467485573035077711703626496),(243749999,10481483131673449788470360150831678049336284408457262780329474),(243749400,8984123000934292829323674515283639202246237223227524949898880),(243749399,2994693273224649662707793021772488716471720123483757683887870),(243735025,2994693273224649662707793021772488716471720123483757683887870),(243735024,(-1497343937790849903089824065302561714031290546029322869450686)),(243735000,10481483131673449788470360150831678049336284408457262780329474),(243734999,4492037211015499565797617087075050430503010669513080553338556),(243734400,(-4492053403963806621854478657320527563561767308713495514318464)),(243734399,(-1497343937790849903089824065302561714031290546029322869450686)),(10171251,830751871538703613632443446583862549858986936015382251571966240960),(10171250,1661515721904476691564578453351941233957737239605718989729582262080),(10171226,415376684444019523716101532276409509892994688222479853003390339072),(10171225,(-2994704068530006862236509700850600561121337731259060699881280)),(10156251,2907678717062254204016592318209013706879697931775233791723836212288),(10156250,4569264815319295207887583162878305470214276885761044363864180149442),(10156226,2076910374643077162277835456962277702253384066417588340070705872704),(10156225,(-14973714659119341242368297272138080112329382997079924584158210)),(10155651,415382673841361278372626476579132132982272281280334595821774108222),(10155650,1246154011034776578159184541182557189282758445932291574469304051328),(10155626,(-830766845059046302581797714561100456587466775310460221915299908990)),(10155625,830769839817091553950013303200588865677563951902165948375778250560),(10141251,830751871538703613632443446583862549858986936015382251571966240960),(10141250,1661515721904476691564578453351941233957737239605718989729582262080),(10141226,415376684444019523716101532276409509892994688222479853003390339072),(10141225,(-2994704068530006862236509700850600561121337731259060699881280)),(10140651,415375187094684089916341914307453039965992247792902398568575901888),(10140650,1246131550686791667355407215369972910352542745575593363636056461312),(10140626,(-830751871538703613632443446583862549858986936015382251571966240960)),(10140625,830754866242772143639305683093563400459548057353113510632666122240),(9780626,830754866242772143639305683093563400459548057353113510632666122240),(9780625,2907689198696521047514427688593748803736326927070708582315968796672),(9780624,830754866242772143639305683093563400459548057353113510632666122240),(9780601,415376684444019523716101532276409509892994688222479853003390339072),(9780600,415384171217685024209171237981968323605194494030125626093525800768),(9765626,2907689198696521047514427688593748803736326927070708582315968796672),(9765625,8307858618689842664119047212298860196158604855840494900944397604798),(9765624,2907689198696521047514427688593748803736326927070708582315968796672),(9765601,2076910374643077162277835456962277702253384066417588340070705872704),(9765600,2076947808997196713603049537365108213259305962442901120522166111426),(9765026,415384171217685024209171237981968323605194494030125626093525800768),(9765025,2076947808997196713603049537365108213259305962442901120522166111426),(9765024,415384171217685024209171237981968323605194494030125626093525800768),(9765001,(-415384171217685024209171237981968323605194494030125626093525800768)),(9765000,(-415391658126292571325432691305985899432934494193139691174062285442)),(9750626,830754866242772143639305683093563400459548057353113510632666122240),(9750625,2907689198696521047514427688593748803736326927070708582315968796672),(9750624,830754866242772143639305683093563400459548057353113510632666122240),(9750601,415376684444019523716101532276409509892994688222479853003390339072),(9750600,415384171217685024209171237981968323605194494030125626093525800768),(9750026,415376684444019523716101532276409509892994688222479853003390339072),(9750025,2076910374643077162277835456962277702253384066417588340070705872704),(9750024,415376684444019523716101532276409509892994688222479853003390339072),(9750001,(-415376684444019523716101532276409509892994688222479853003390339072)),(9750000,(-415384171217685024209171237981968323605194494030125626093525800768)),(406226,415378181787957314566004622100474812454708719513025882326259789758),(406225,1246140534809792601648236539044488193991744991812816591161006360192),(405626,830766845075239250888853771422670702064599834067099422330260888898),(405625,1661548663902921452545776764266461252328657057960497791688883698432),(405601,(-2994709466172956718764654592017965849530476762684172644867778)),(405600,5989429727709643166615881493511150485774517099743767266011010),(391226,415388663271088988015793092460625644132758055797434339589040119232),(391225,1246171979410322850418178408005155351311414723623074896397659885568),(390626,3738548880682819016957474450039219585150633852611089308124370984836),(390625,6231018620658421248275589751177166773991709787438858971690567781884),(390601,(-415411123867367108945341428578662110011084365441992727522276941762)),(390600,830823745213614950414047247174261711369214807891290396854701148290),(390026,415388663271088988015793092460625644132758055797434339589040119232),(390025,1246171979410322850418178408005155351311414723623074896397659885568),(390001,(-415388663271088988015793092460625644132758055797434339589040119232)),(390000,830778823940092488242842626875104149316766198139389175900728149440),(375626,830766845075239250888853771422670702064599834067099422330260888898),(375625,1661548663902921452545776764266461252328657057960497791688883698432),(375601,(-2994709466172956718764654592017965849530476762684172644867778)),(375600,5989429727709643166615881493511150485774517099743767266011010),(375026,415378181787957314566004622100474812454708719513025882326259789758),(375025,1246140534809792601648236539044488193991744991812816591161006360192),(375001,(-415378181787957314566004622100474812454708719513025882326259789758)),(375000,830757860936045368288968390886585172948264529073236994390350010110),(15625,2492294545844569179807421080227045383274503437745108165630310411520),(15624,1661509732474748981921411837470447722807251465088619245962316251070),(15601,415385668577815763366130384667603871644041584077310855831356231362),(15600,4984662462891508612281037622471910383860736619126981840144459677826),(15599,415385668577815763366130384667603871644041584077310855831356231362),(15025,415399144921548838193214077562561383573462173795514930715093965568),(15024,415385668577815763366130384667603871644041584077310855831356231362),(15001,1661559145423836899049862529894829397019109390742241515936481508288),(15000,9969536056978211267944828169758925234576291462900406550972460696250),(14999,1661559145423836899049862529894829397019109390742241515936481508288),(14976,415385668577815763366130384667603871644041584077310855831356231362),(14975,415399144921548838193214077562561383573462173795514930715093965568),(625,3323115296256957268273182080685734397833077862494667678299767853890),(624,2492294545844569179807421080227045383274503437745108165630310411520),(601,415399144921548838193214077562561383573462173795514930715093965568),(600,5815573057000660665454797027250104909025060157319060745141826181054),(599,415399144921548838193214077562561383573462173795514930715093965568),(25,5815573057000660665454797027250104909025060157319060745141826181054),(24,4984662462891508612281037622471910383860736619126981840144459677826),(1,9969536056978211267944828169758925234576291462900406550972460696250),(0,22847523493049649969172244299542783180904504327432895157796831178500)]
def codeData:List (List ℤ):=[[0,0,0,0,0,(-1),0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,(-25),(-25),0,0,0,0],[0,0,0,0,0,0,0,(-625),(-625),0,0,0],[0,0,0,0,0,0,0,0,(-15625),0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0],[0,0,25,0,0,0,0,0,0,390625,0,0],[0,0,25,625,0,0,0,0,0,0,9765625,0],[0,0,0,625,15625,0,0,0,0,0,0,244140625],[0,0,0,0,0,0,(-390625),0,0,0,(-390625),0],[0,0,0,0,0,0,0,(-9765625),0,390625,0,(-9765625)],[0,0,0,0,0,0,0,0,(-244140625),0,9765625,0]]
def code (i j:Fin 12):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 12)×ℕ):=[((0,[0,1,5]),4095),((1,[0,1,2,5,6]),4095),((2,[1,2,3,6,7]),4095),((3,[2,3,4,7,8]),4095),((4,[3,4,8]),4095),((5,[0,1,5,6,9]),4095),((6,[1,2,5,6,7,9,10]),4094),((7,[2,3,6,7,8,10,11]),4092),((8,[3,4,7,8,11]),4088),((9,[5,6,9,10]),4064),((10,[6,7,9,10,11]),4032),((11,[7,8,10,11]),3456)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,4095)],[(1,4094),(2,4093),(32,4063)],[(3,4092),(5,4090),(6,4089),(33,4062),(34,4061),(36,4059),(65,4030),(66,4029),(96,3999)],[(7,4088),(11,4084),(13,4082),(14,4081),(35,4060),(37,4058),(38,4057),(41,4054),(42,4053),(44,4051),(67,4028),(69,4026),(70,4025),(73,4022),(74,4021),(97,3998),(98,3997),(100,3995),(104,3991),(131,3964),(133,3962),(134,3961),(161,3934),(162,3933),(164,3931),(193,3902),(194,3901),(224,3871)],[(15,4080),(23,4072),(27,4068),(29,4066),(30,4065),(39,4056),(43,4052),(45,4050),(46,4049),(51,4044),(53,4042),(54,4041),(57,4038),(58,4037),(60,4035),(71,4024),(75,4020),(77,4018),(78,4017),(83,4012),(85,4010),(86,4009),(89,4006),(90,4005),(101,3994),(102,3993),(105,3990),(106,3989),(108,3987),(113,3982),(114,3981),(116,3979),(120,3975),(135,3960),(139,3956),(141,3954),(142,3953),(147,3948),(149,3946),(150,3945),(163,3932),(165,3930),(166,3929),(169,3926),(170,3925),(172,3923),(177,3918),(178,3917),(180,3915),(195,3900),(197,3898),(198,3897),(201,3894),(202,3893),(209,3886),(210,3885),(225,3870),(226,3869),(228,3867),(232,3863),(240,3855),(263,3832),(267,3828),(269,3826),(270,3825),(291,3804),(293,3802),(294,3801),(297,3798),(298,3797),(300,3795),(323,3772),(325,3770),(326,3769),(329,3766),(330,3765),(353,3742),(354,3741),(356,3739),(360,3735),(387,3708),(389,3706),(390,3705),(417,3678),(418,3677),(420,3675),(449,3646),(450,3645),(480,3615)],[(31,4064),(47,4048),(55,4040),(59,4036),(61,4034),(62,4033),(79,4016),(87,4008),(91,4004),(93,4002),(94,4001),(109,3986),(110,3985),(117,3978),(118,3977),(121,3974),(122,3973),(124,3971),(143,3952),(151,3944),(155,3940),(157,3938),(158,3937),(171,3924),(173,3922),(174,3921),(179,3916),(181,3914),(182,3913),(185,3910),(186,3909),(188,3907),(203,3892),(205,3890),(206,3889),(211,3884),(213,3882),(214,3881),(217,3878),(218,3877),(233,3862),(234,3861),(236,3859),(241,3854),(242,3853),(244,3851),(248,3847),(271,3824),(279,3816),(283,3812),(285,3810),(286,3809),(295,3800),(299,3796),(301,3794),(302,3793),(307,3788),(309,3786),(310,3785),(313,3782),(314,3781),(316,3779),(327,3768),(331,3764),(333,3762),(334,3761),(339,3756),(341,3754),(342,3753),(345,3750),(346,3749),(357,3738),(358,3737),(361,3734),(362,3733),(364,3731),(369,3726),(370,3725),(372,3723),(376,3719),(391,3704),(395,3700),(397,3698),(398,3697),(403,3692),(405,3690),(406,3689),(419,3676),(421,3674),(422,3673),(425,3670),(426,3669),(428,3667),(433,3662),(434,3661),(436,3659),(451,3644),(453,3642),(454,3641),(457,3638),(458,3637),(465,3630),(466,3629),(481,3614),(482,3613),(484,3611),(488,3607),(496,3599)],[(63,4032),(95,4000),(111,3984),(119,3976),(123,3972),(125,3970),(126,3969),(159,3936),(175,3920),(183,3912),(187,3908),(189,3906),(190,3905),(207,3888),(215,3880),(219,3876),(221,3874),(222,3873),(235,3860),(237,3858),(238,3857),(243,3852),(245,3850),(246,3849),(249,3846),(250,3845),(252,3843),(287,3808),(303,3792),(311,3784),(315,3780),(317,3778),(318,3777),(335,3760),(343,3752),(347,3748),(349,3746),(350,3745),(359,3736),(363,3732),(365,3730),(366,3729),(371,3724),(373,3722),(374,3721),(377,3718),(378,3717),(380,3715),(399,3696),(407,3688),(423,3672),(427,3668),(429,3666),(430,3665),(435,3660),(437,3658),(438,3657),(455,3640),(459,3636),(461,3634),(462,3633),(467,3628),(469,3626),(470,3625),(483,3612),(485,3610),(486,3609),(489,3606),(490,3605),(492,3603),(497,3598),(498,3597),(500,3595),(543,3552),(559,3536),(567,3528),(571,3524),(573,3522),(574,3521),(591,3504),(599,3496),(603,3492),(605,3490),(606,3489),(621,3474),(622,3473),(629,3466),(630,3465),(633,3462),(634,3461),(636,3459),(655,3440),(663,3432),(667,3428),(669,3426),(670,3425),(683,3412),(685,3410),(686,3409),(691,3404),(693,3402),(694,3401),(697,3398),(698,3397),(700,3395),(715,3380),(717,3378),(718,3377),(723,3372),(725,3370),(726,3369),(729,3366),(730,3365),(745,3350),(746,3349),(748,3347),(753,3342),(754,3341),(756,3339),(760,3335),(783,3312),(791,3304),(795,3300),(797,3298),(798,3297),(807,3288),(811,3284),(813,3282),(814,3281),(819,3276),(821,3274),(822,3273),(825,3270),(826,3269),(828,3267),(839,3256),(843,3252),(845,3250),(846,3249),(851,3244),(853,3242),(854,3241),(857,3238),(858,3237),(869,3226),(870,3225),(873,3222),(874,3221),(876,3219),(881,3214),(882,3213),(884,3211),(888,3207),(903,3192),(907,3188),(909,3186),(910,3185),(915,3180),(917,3178),(918,3177),(931,3164),(933,3162),(934,3161),(937,3158),(938,3157),(940,3155),(945,3150),(946,3149),(948,3147),(963,3132),(965,3130),(966,3129),(969,3126),(970,3125),(977,3118),(978,3117),(993,3102),(994,3101),(996,3099),(1000,3095),(1008,3087)],[(127,3968),(191,3904),(223,3872),(239,3856),(247,3848),(251,3844),(253,3842),(319,3776),(351,3744),(367,3728),(375,3720),(379,3716),(381,3714),(415,3680),(431,3664),(439,3656),(443,3652),(445,3650),(463,3632),(471,3624),(475,3620),(477,3618),(487,3608),(491,3604),(493,3602),(499,3596),(501,3594),(505,3590),(575,3520),(607,3488),(623,3472),(631,3464),(635,3460),(637,3458),(671,3424),(687,3408),(695,3400),(699,3396),(701,3394),(719,3376),(727,3368),(731,3364),(733,3362),(747,3348),(749,3346),(755,3340),(757,3338),(761,3334),(799,3296),(815,3280),(823,3272),(827,3268),(829,3266),(847,3248),(855,3240),(859,3236),(861,3234),(871,3224),(875,3220),(877,3218),(883,3212),(885,3210),(889,3206),(911,3184),(919,3176),(923,3172),(925,3170),(935,3160),(939,3156),(941,3154),(947,3148),(949,3146),(953,3142),(967,3128),(971,3124),(973,3122),(979,3116),(981,3114),(985,3110),(995,3100),(997,3098),(1001,3094),(1009,3086),(1087,3008),(1119,2976),(1135,2960),(1143,2952),(1147,2948),(1149,2946),(1183,2912),(1199,2896),(1207,2888),(1211,2884),(1213,2882),(1231,2864),(1239,2856),(1243,2852),(1245,2850),(1259,2836),(1261,2834),(1267,2828),(1269,2826),(1273,2822),(1311,2784),(1327,2768),(1335,2760),(1339,2756),(1341,2754),(1359,2736),(1367,2728),(1371,2724),(1373,2722),(1383,2712),(1387,2708),(1389,2706),(1395,2700),(1397,2698),(1401,2694),(1423,2672),(1431,2664),(1447,2648),(1451,2644),(1453,2642),(1459,2636),(1461,2634),(1479,2616),(1483,2612),(1485,2610),(1491,2604),(1493,2602),(1507,2588),(1509,2586),(1513,2582),(1521,2574),(1567,2528),(1583,2512),(1591,2504),(1595,2500),(1597,2498),(1615,2480),(1623,2472),(1627,2468),(1629,2466),(1645,2450),(1653,2442),(1657,2438),(1679,2416),(1687,2408),(1691,2404),(1693,2402),(1707,2388),(1709,2386),(1715,2380),(1717,2378),(1721,2374),(1739,2356),(1741,2354),(1747,2348),(1749,2346),(1753,2342),(1769,2326),(1777,2318),(1807,2288),(1815,2280),(1819,2276),(1821,2274),(1831,2264),(1835,2260),(1837,2258),(1843,2252),(1845,2250),(1849,2246),(1863,2232),(1867,2228),(1869,2226),(1875,2220),(1877,2218),(1881,2214),(1893,2202),(1897,2198),(1905,2190),(1927,2168),(1931,2164),(1933,2162),(1939,2156),(1941,2154),(1955,2140),(1957,2138),(1961,2134),(1969,2126),(1987,2108),(1989,2106),(1993,2102),(2001,2094),(2017,2078)],[(255,3840),(383,3712),(447,3648),(479,3616),(495,3600),(503,3592),(507,3588),(639,3456),(703,3392),(735,3360),(751,3344),(759,3336),(763,3332),(831,3264),(863,3232),(879,3216),(887,3208),(891,3204),(927,3168),(943,3152),(951,3144),(955,3140),(975,3120),(983,3112),(987,3108),(999,3096),(1003,3092),(1011,3084),(1151,2944),(1215,2880),(1247,2848),(1263,2832),(1271,2824),(1275,2820),(1343,2752),(1375,2720),(1391,2704),(1399,2696),(1403,2692),(1439,2656),(1455,2640),(1463,2632),(1467,2628),(1487,2608),(1495,2600),(1499,2596),(1511,2584),(1515,2580),(1523,2572),(1599,2496),(1631,2464),(1647,2448),(1655,2440),(1659,2436),(1695,2400),(1711,2384),(1719,2376),(1723,2372),(1743,2352),(1751,2344),(1755,2340),(1771,2324),(1779,2316),(1823,2272),(1839,2256),(1847,2248),(1851,2244),(1871,2224),(1879,2216),(1883,2212),(1895,2200),(1899,2196),(1907,2188),(1935,2160),(1943,2152),(1947,2148),(1959,2136),(1963,2132),(1971,2124),(1991,2104),(1995,2100),(2003,2092),(2019,2076),(2175,1920),(2239,1856),(2271,1824),(2287,1808),(2295,1800),(2299,1796),(2367,1728),(2399,1696),(2415,1680),(2423,1672),(2427,1668),(2463,1632),(2479,1616),(2487,1608),(2491,1604),(2511,1584),(2519,1576),(2523,1572),(2535,1560),(2539,1556),(2547,1548),(2623,1472),(2655,1440),(2671,1424),(2679,1416),(2683,1412),(2719,1376),(2735,1360),(2743,1352),(2747,1348),(2767,1328),(2775,1320),(2779,1316),(2795,1300),(2803,1292),(2847,1248),(2863,1232),(2871,1224),(2875,1220),(2895,1200),(2903,1192),(2907,1188),(2919,1176),(2923,1172),(2931,1164),(2959,1136),(2967,1128),(2971,1124),(2983,1112),(2987,1108),(2995,1100),(3015,1080),(3019,1076),(3027,1068),(3043,1052),(3135,960),(3167,928),(3183,912),(3191,904),(3195,900),(3231,864),(3247,848),(3255,840),(3259,836),(3279,816),(3287,808),(3291,804),(3307,788),(3315,780),(3359,736),(3375,720),(3383,712),(3387,708),(3407,688),(3415,680),(3419,676),(3431,664),(3435,660),(3443,652),(3471,624),(3479,616),(3495,600),(3499,596),(3507,588),(3527,568),(3531,564),(3539,556),(3555,540),(3615,480),(3631,464),(3639,456),(3643,452),(3663,432),(3671,424),(3675,420),(3727,368),(3735,360),(3739,356),(3755,340),(3763,332),(3787,308),(3795,300),(3855,240),(3863,232),(3867,228),(3879,216),(3883,212),(3891,204),(3911,184),(3915,180),(3923,172),(3975,120),(3979,116),(3987,108),(4003,92),(4035,60)],[(511,3584),(767,3328),(895,3200),(959,3136),(991,3104),(1007,3088),(1015,3080),(1279,2816),(1407,2688),(1471,2624),(1503,2592),(1519,2576),(1527,2568),(1663,2432),(1727,2368),(1759,2336),(1775,2320),(1783,2312),(1855,2240),(1887,2208),(1903,2192),(1911,2184),(1951,2144),(1967,2128),(1975,2120),(1999,2096),(2007,2088),(2023,2072),(2303,1792),(2431,1664),(2495,1600),(2527,1568),(2543,1552),(2551,1544),(2687,1408),(2751,1344),(2783,1312),(2799,1296),(2807,1288),(2879,1216),(2911,1184),(2927,1168),(2935,1160),(2975,1120),(2991,1104),(2999,1096),(3023,1072),(3031,1064),(3047,1048),(3199,896),(3263,832),(3295,800),(3311,784),(3319,776),(3391,704),(3423,672),(3439,656),(3447,648),(3487,608),(3503,592),(3511,584),(3535,560),(3543,552),(3559,536),(3647,448),(3679,416),(3695,400),(3703,392),(3743,352),(3759,336),(3767,328),(3791,304),(3799,296),(3871,224),(3887,208),(3895,200),(3919,176),(3927,168),(3943,152),(3983,112),(3991,104),(4007,88),(4039,56)],[(1023,3072),(1535,2560),(1791,2304),(1919,2176),(1983,2112),(2015,2080),(2559,1536),(2815,1280),(2943,1152),(3007,1088),(3039,1056),(3327,768),(3455,640),(3519,576),(3551,544),(3711,384),(3775,320),(3807,288),(3903,192),(3935,160),(3999,96)],[(2047,2048),(3071,1024),(3583,512),(3839,256),(3967,128),(4031,64)],[(4095,0)]]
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
  let θ':Fin 25→Fin 25→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 25) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 25) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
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
end SevenPatch11
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch24
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1),(2,(-1))}
def sites:Fin 25→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),(0,(-2),false),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true),(2,(-2),false),(2,(-2),true),(2,(-1),true)]
def lidx:Fin 13→Fin 25:=![2,4,6,9,11,13,14,16,18,20,21,23,24]
def ridx:Fin 12→Fin 25:=![0,1,3,5,7,8,10,12,15,17,19,22]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 12):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 12)):=[[0,1],[1,2],[2,3],[0,4,5],[1,5,6],[2,6,7],[3,7],[4,8],[5,8,9],[6,9,10],[7,10],[8,11],[9,11]]
def E (i:Fin 13) (j:Fin 12):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 12):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 12)):=[[0,1,4,5],[0,1,2,5,6],[1,2,3,6,7],[2,3,7],[0,4,5,8],[0,1,4,5,6,8,9],[1,2,5,6,7,9,10],[2,3,6,7,10],[4,5,8,9,11],[5,6,8,9,10,11],[6,7,9,10],[8,9,11]]
def opts (i:Fin 12):List (Fin 12):=go[i.val]?.getD []
def A (i j:Fin 12):Prop:=i≠j∧j∈opts i
instance (i j:Fin 12):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,0,0,0,3,3,0,0,0,0,0,0],[0,0,1,0,0,4,4,0,0,0,0,0],[0,1,0,2,0,0,5,5,0,0,0,0],[0,0,2,0,0,0,0,6,0,0,0,0],[3,0,0,0,0,3,0,0,7,0,0,0],[3,4,0,0,3,0,4,0,8,8,0,0],[0,4,5,0,0,4,0,5,0,9,9,0],[0,0,5,6,0,0,5,0,0,0,10,0],[0,0,0,0,7,8,0,0,0,8,0,11],[0,0,0,0,0,8,9,0,8,0,9,12],[0,0,0,0,0,0,9,10,0,9,0,0],[0,0,0,0,0,0,0,0,11,12,0,0]]
def via (i j:Fin 12):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 12):ℕ:=([2,3,3,2,2,3,3,3,3,3,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 25×Fin 25):=[(0,9),(1,11),(5,6),(15,16),(17,18),(19,20),(22,23)]
def pathList:List (List (Fin 25×Fin 25)) :=[[(12,13),(13,3),(3,4),(4,1),(1,2),(2,0)],[(12,13),(13,3),(3,4),(4,1)],[(12,13),(13,3),(3,4),(4,1),(1,2)],[(12,13),(13,3)],[(12,13),(13,3),(3,4)],[(12,14),(14,5)],[(12,13),(13,3),(3,6)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7)],[(12,13),(13,10),(10,11),(11,8)],[(12,13),(13,10),(10,11),(11,8),(8,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,14)],[(12,13),(13,10),(10,11),(11,8),(8,18),(18,15)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7),(7,16)],[(12,13),(13,10),(10,20),(20,17)],[(12,13),(13,10),(10,11),(11,8),(8,18)],[(12,21),(21,19)],[(12,13),(13,10),(10,20)],[(12,21)],[(12,13),(13,10),(10,20),(20,17),(17,24),(24,22)],[(12,13),(13,10),(10,11),(11,8),(8,18),(18,15),(15,23)],[(12,13),(13,10),(10,20),(20,17),(17,24)]]
def paths (i:Fin 25):List (Fin 25×Fin 25):=pathList[i.val]?.getD []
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
lemma deg_count:∀ i:Fin 12,(Finset.univ.filter (fun x:Fin 13=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(244156250,406250,243750000,2),(10156225,390625,9765600,2),(9764975,(-650),9765625,2),(406274,15649,390625,2),(390624,(-25),390649,2)],[(244156250,406250,243750000,24),(10156225,390625,9765600,20),(9764975,(-650),9765625,26),(406274,15649,390625,22),(390624,(-25),390649,20)],[(253921875,10171875,243750000,2),(253906225,10156250,243749975,2),(244156250,406250,243750000,104),(244156249,406225,243750024,2),(244156225,406250,243749975,2),(244140624,390649,243749975,2),(10171899,(-233984375),244156274,2),(10171874,406250,9765624,2),(10171850,406250,9765600,2),(10156225,390625,9765600,74),(10155624,390000,9765624,2),(9764999,(-650),9765649,2),(9764975,(-650),9765625,122),(406274,15649,390625,86),(390624,(-25),390649,74),(389999,(-9765601),10155600,2)],[(253921875,10156250,243765625,14),(253906225,10156250,243749975,12),(253514975,9765000,243749975,2),(244156875,391250,243765625,2),(244156250,390625,243765625,200),(244156249,15624,244140625,14),(244156225,15600,244140625,12),(244155625,390000,243765625,2),(244140624,(-1),244140625,12),(233985025,650,233984375,2),(10171899,15649,10156250,12),(10171874,15624,10156250,12),(10171850,15600,10156250,10),(10156225,(-25),10156250,124),(10155624,(-1),10155625,14),(9780600,15600,9765000,2),(9764999,(-650),9765649,16),(9764975,(-650),9765625,254),(9749350,(-15650),9765000,2),(406899,15649,391250,2),(406274,15649,390625,146),(405649,15649,390000,2),(390624,(-1),390625,124),(389999,(-1),390000,12)],[(253921875,406250,253515625,30),(253921250,15000,253906250,2),(253921249,(-650),253921899,2),(253921225,14975,253906250,2),(253906225,9765600,244140625,22),(253905624,(-626),253906250,2),(253514975,9765600,243749375,10),(244156875,391250,243765625,8),(244156250,390625,243765625,168),(244156249,390600,243765649,32),(244156225,406250,243749975,22),(244155625,15000,244140625,8),(244155624,14975,244140649,2),(244155600,14975,244140625,2),(244140624,(-1),244140625,22),(244139999,390600,243749399,2),(233985025,(-9765000),243750025,10),(10171899,406250,9765649,22),(10171874,(-1),10171875,24),(10171850,406250,9765600,16),(10171274,(-601),10171875,2),(10156225,390625,9765600,90),(10155624,(-626),10156250,32),(9780624,(-626),9781250,2),(9780600,15000,9765600,8),(9764999,(-1),9765000,38),(9764975,(-25),9765000,232),(9749350,(-650),9750000,8),(406899,15649,391250,6),(406274,15649,390625,102),(405649,(-601),406250,6),(390624,(-1),390625,92),(389999,(-1),390000,22)],[(253921875,9781250,244140625,20),(253921250,390000,253531250,6),(253921249,10156249,243765000,8),(253921225,(-649),253921874,4),(253906225,9765625,244140600,12),(253905624,10156249,243749375,6),(253530600,9780625,243749975,2),(253514999,(-626),253515625,2),(253514975,9765625,243749350,10),(244156875,406875,243750000,8),(244156250,15625,244140625,52),(244156249,390600,243765649,3),(244156249,15624,244140625,23),(244156225,406249,243749976,14),(244155625,15000,244140625,8),(244155624,14975,244140649,6),(244155600,405600,243750000,4),(244140624,390649,243749975,14),(244139999,(-16275),244156274,4),(234000650,(-9765600),243766250,2),(233985025,(-9764976),243750001,10),(233985001,650,233984351,2),(10171899,406250,9765649,12),(10171874,406250,9765624,16),(10171850,406225,9765625,8),(10171274,(-233985000),244156274,4),(10156225,(-243750025),253906250,20),(10155624,(-626),10156250,26),(9780624,(-390625),10171249,6),(9780600,15600,9765000,8),(9764999,(-650),9765649,28),(9764975,(-650),9765625,80),(9749350,(-243765650),253515000,8),(406899,15625,391274,3),(406899,650,406249,1),(406274,(-9750000),10156274,20),(405649,15024,390625,4),(390624,(-243750025),244140649,10),(390624,(-25),390649,14),(389999,(-9765601),10155600,14)],[(253921875,10171250,243750625,2),(253921250,15000,253906250,2),(253921249,10155625,243765624,1),(253921249,10155600,243765649,5),(253921225,405600,253515625,2),(253905624,(-1),253905625,4),(253530624,(-391250),253921874,2),(253530600,15600,253515000,2),(253514999,(-16275),253531274,2),(253514975,9765000,243749975,2),(244156875,16275,244140600,2),(244156250,15625,244140625,4),(244156249,390625,243765624,3),(244156249,14999,244141250,1),(244156225,391250,243764975,1),(244156225,389975,243766250,1),(244155625,15000,244140625,2),(244155624,15624,244140000,4),(244155600,405625,243749975,2),(244140624,(-15650),244156274,2),(244139999,24,244139975,2),(234000650,650,234000000,2),(233985025,625,233984400,2),(233985001,(-14999),234000000,2),(10155624,389975,9765649,4),(9780624,(-243750625),253531249,2),(9780600,(-390649),10171249,2),(9764999,(-1),9765000,4),(9764975,(-626),9765601,6),(9749350,(-234000024),243749374,2),(390624,(-1),390625,2),(389999,(-243766275),244156274,2)]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 13):∀ a∈as k.val,SevenLoss.splitOK 12 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 141039 13 [(253921899,1522663393269428877848716185801586447163878274014769650887926681600),(253921875,(-507568259291591058934117886265008528845922819251493592036428598080)),(253921874,1015113127269255613178085865963611079719080149327368950186198846718),(253921850,3598658283549807302134468102975017635447591631483142893159360),(253921274,507552065319746859916163204704696527032599573211128760573964696640),(253921250,(-507555663965272829308158308181114632144623075129732763457771274558)),(253921249,(-1522657995285192953894951832723786526622020773028262224733463806080)),(253921225,(-507553864645699234062625423314393472556821626606004703585534412800)),(253906274,1522663393269428877848716185801586447163878274014769650887926681600),(253906250,3045364572543327854154418336210853225786141585700405256783787523840),(253906249,1015109528623729643786090762487192974607056647408764947302392268800),(253906225,(-10795987608275064190328482512081271465745053857405308001025920)),(253905649,507552065319746859916163204704696527032599573211128760573964696640),(253905625,2030219057234701707156874493982701079308501349144502414345697956158),(253905624,(-1015105929965446093978788628019089999589421199817133464159499109440)),(253905600,1522663393269428877848716185801586447163878274014769650887926681600),(253531274,1522657995285192953894951832723786526622020773028262224733463806080),(253531250,2030231652561019936782834072066594976009801093266263242924355279680),(253531249,1015102331319920124586793524542671894477397697898529461275692531522),(253531225,1015105929965446093978788628019089999589421199817133464159499109440),(253530649,507550266000173264670630319837975367444798124687400700701727834882),(253530625,1015107729285019689224321512885811159177222648340861524031735971198),(253530624,(-507550266000173264670630319837975367444798124687400700701727834882)),(253530600,(-507552065319746859916163204704696527032599573211128760573964696640)),(253515649,1522663393269428877848716185801586447163878274014769650887926681600),(253515625,5075630412661035513195114900086271570142058544329723099048864819200),(253515624,1015105929965446093978788628019089999589421199817133464159499109440),(253515601,1522663393269428877848716185801586447163878274014769650887926681600),(253515600,1015120324611337918850281090969705055878522392462622352610393294720),(253515024,507552065319746859916163204704696527032599573211128760573964696640),(253515000,3045342980510701954715387053163484896141079794069904133238317264640),(253514999,(-507552065319746859916163204704696527032599573211128760573964696640)),(253514976,507552065319746859916163204704696527032599573211128760573964696640),(253514975,(-507559262629935158016389776392193393098679127592512129739997288320)),(244156899,507553864645699234062625423314393472556821626606004703585534412800),(244156875,(-507557463303982783869927557782496447574457074197636186728427572160)),(244156274,2537801711255109146330726425350556857669827010516261643900897076160),(244156250,(-1015147314845079694752184722507095103907228565234598912925340298242)),(244156249,(-1015123923256863888242276194446123160990545894381226355494199872638)),(244156225,(-507562861307355134980353533187208608304065318264986165881965722560)),(244155649,507553864645699234062625423314393472556821626606004703585534412800),(244155625,(-507557463303982783869927557782496447574457074197636186728427572160)),(244155624,(-1015105929965446093978788628019089999589421199817133464159499109440)),(244155600,(-507553864645699234062625423314393472556821626606004703585534412800)),(244141274,507553864645699234062625423314393472556821626606004703585534412800),(244141250,2030226254576784012829069718988795055467943592279755816769892404160),(244140649,2537801711255109146330726425350556857669827010516261643900897076160),(244140625,5583238257850765115754218604662826899150109450206302846445863510082),(244140624,(-507562861307355134980353533187208608304065318264986165881965722560)),(244140600,1522690383286290701241511821926754697350797566631778200587859816320),(244140024,507553864645699234062625423314393472556821626606004703585534412800),(244140000,2030226254576784012829069718988795055467943592279755816769892404160),(244139999,(-507553864645699234062625423314393472556821626606004703585534412800)),(244139975,1522663393269428877848716185801586447163878274014769650887926681600),(243766275,1015105929965446093978788628019089999589421199817133464159499109440),(243766274,507555663965272829308158308181114632144623075129732763457771274558),(243766250,2030231652561019936782834072066594976009801093266263242924355279680),(243765650,2030226254576784012829069718988795055467943592279755816769892404160),(243765649,5075607021091956066001442736759960283067408424020525905016143829440),(243765625,10151339996716481447331498868280053932137700185784335546283102996484),(243765624,2030219057234701707156874493982701079308501349144502414345697956158),(243765600,2030226254576784012829069718988795055467943592279755816769892404160),(243765024,507555663965272829308158308181114632144623075129732763457771274558),(243765000,2030231652561019936782834072066594976009801093266263242924355279680),(243764999,1015102331319920124586793524542671894477397697898529461275692531522),(243764975,1015105929965446093978788628019089999589421199817133464159499109440),(243750650,1015120324611337918850281090969705055878522392462622352610393294720),(243750649,507557463303982783869927557782496447574457074197636186728427572160),(243750626,1015105929965446093978788628019089999589421199817133464159499109440),(243750625,4060506489404171624952838705640148409151512649948496743554664946562),(243750601,507557463303982783869927557782496447574457074197636186728427572160),(243750025,2030255044072690034665855609310562095982320912052674124027608062080),(243750024,5075625014657663162084688924681559409412450300262373119895326668800),(243750001,2030226254576784012829069718988795055467943592279755816769892404160),(243750000,19795385238116010176267483062190687380143663727214347251509675843516),(243749999,2030226254576784012829069718988795055467943592279755816769892404160),(243749976,5075625014657663162084688924681559409412450300262373119895326668800),(243749975,2030255044072690034665855609310562095982320912052674124027608062080),(243749399,507557463303982783869927557782496447574457074197636186728427572160),(243749375,4060506489404171624952838705640148409151512649948496743554664946562),(243749374,1015105929965446093978788628019089999589421199817133464159499109440),(243749351,507557463303982783869927557782496447574457074197636186728427572160),(243749350,1015120324611337918850281090969705055878522392462622352610393294720),(234000650,(-507552065319746859916163204704696527032599573211128760573964696640)),(234000649,507550266000173264670630319837975367444798124687400700701727834882),(234000625,1015107729285019689224321512885811159177222648340861524031735971198),(234000025,1015105929965446093978788628019089999589421199817133464159499109440),(234000024,1522657995285192953894951832723786526622020773028262224733463806080),(234000000,2030231652561019936782834072066594976009801093266263242924355279680),(233985025,(-507559262629935158016389776392193393098679127592512129739997288320)),(233985024,507552065319746859916163204704696527032599573211128760573964696640),(233985001,(-507552065319746859916163204704696527032599573211128760573964696640)),(233985000,3045342980510701954715387053163484896141079794069904133238317264640),(233984976,507552065319746859916163204704696527032599573211128760573964696640),(233984400,1015120324611337918850281090969705055878522392462622352610393294720),(233984399,1522663393269428877848716185801586447163878274014769650887926681600),(233984376,1015105929965446093978788628019089999589421199817133464159499109440),(233984375,5075630412661035513195114900086271570142058544329723099048864819200),(233984351,1522663393269428877848716185801586447163878274014769650887926681600),(10171899,(-10795987608275064190328482512081271465745053857405308001025920)),(10171875,1015138317966543841325348617222058170318197993420649440013895119680),(10171874,(-14394633134244456185431958930186383489246972461408191807603838)),(10171850,(-7197329324725256888194014409106253830297462225922165107866560)),(10171274,(-3598645525969391995103476418105112023501918604002883806577918)),(10171250,1015113127269255613178085865963611079719080149327368950186198846718),(10171249,1015113127269255613178085865963611079719080149327368950186198846718),(10171225,1015109528623729643786090762487192974607056647408764947302392268800),(10156274,1522690383286290701241511821926754697350797566631778200587859816320),(10156250,4060553272453027863479593726309314444640063712322784570395721969602),(10156249,1015127521978935566261158288739546089046732248366792034705894093760),(10156225,(-17993482782405033913589075507902234143961950144622278408280962)),(10155649,507561061949508753261922661258914552686480576116240189612234150078),(10155625,3045364572543327854154418336210853225786141585700405256783787523840),(10155624,(-1015123923256863888242276194446123160990545894381226355494199872638)),(10155600,2537796313251736795220300449945844696940218766448911664747358925760),(9781274,1522674189257037152912906514284098528435344019068627056195927707520),(9781250,2030253244746737660519393390700865150458098858657798181016038345920),(9781249,1015113127269255613178085865963611079719080149327368950186198846718),(9781225,1015116725953054369042978956501602080860886944870990869467500135360),(9780649,507555663965272829308158308181114632144623075129732763457771274558),(9780625,1015118525291764323604748206102983896290720943938894292738156432962),(9780624,(-507555663965272829308158308181114632144623075129732763457771274558)),(9780600,(-507557463303982783869927557782496447574457074197636186728427572160)),(9765649,3045391562713281501844742007922923320776296852078447621029933465600),(9765625,13704558927558927312065958387244512431459857633027284479870601478718),(9765624,2030255043919598210368327573723660251179084938291640309481395255040),(9765601,3045391562713281501844742007922923320776296852078447621029933465600),(9765600,3045450941260684221451646264589797337957134375416372643994935894082),(9765024,1015125722595573842804045444047504976420379893449129778764856170240),(9765000,8628660409475208370464828000918155483160498665729201063932712413444),(9764999,(-1015125722595573842804045444047504976420379893449129778764856170240)),(9764976,1015125722595573842804045444047504976420379893449129778764856170240),(9764975,(-1522722771523404828253841428868856906109111983471104740056344970242)),(9750000,2030253244746737660519393390700865150458098858657798181016038345920),(9749976,1522674189257037152912906514284098528435344019068627056195927707520),(9749975,1015116725953054369042978956501602080860886944870990869467500135360),(9749375,1015118525291764323604748206102983896290720943938894292738156432962),(9749351,507555663965272829308158308181114632144623075129732763457771274558),(9749350,(-507557463303982783869927557782496447574457074197636186728427572160)),(406899,(-3598658283549807302134468102975017635447591631483142893159360)),(406875,1015116725953054369042978956501602080860886944870990869467500135360),(406274,(-17993521055327187902592830939829148523520392088382208801213442)),(406250,2030298228495156730957277148830222266546599215589200500983933782082),(406249,1015127521978935566261158288739546089046732248366792034705894093760),(406225,1015127521978935566261158288739546089046732248366792034705894093760),(405649,(-3598658283549807302134468102975017635447591631483142893159360)),(405625,1015116725953054369042978956501602080860886944870990869467500135360),(405624,1015109528623729643786090762487192974607056647408764947302392268800),(405600,1015109528623729643786090762487192974607056647408764947302392268800),(391274,507562861307355134980353533187208608304065318264986165881965722560),(391250,3045375368684027953516136700280267151860843304515296476638001356800),(390649,2537846695137483613909476596739903578373812598127855225415930044482),(390625,7613628254610338645105132126953224797359376384420541109077692937598),(390624,(-507571858128481639096539012389901374790965588556149325863942693762)),(390600,2537841297038428787812173211830633739943098681822257744645647294402),(390024,507562861307355134980353533187208608304065318264986165881965722560),(390000,3045375368684027953516136700280267151860843304515296476638001356800),(389999,(-507562861307355134980353533187208608304065318264986165881965722560)),(389975,2537796313251736795220300449945844696940218766448911664747358925760),(16275,2030226254576784012829069718988795055467943592279755816769892404160),(16274,507564660646065089542122782788590423733899317332889589152622020162),(16250,3045377168067389676973249544972308264487195659432958732579039280320),(15650,3045375368684027953516136700280267151860843304515296476638001356800),(15649,6090817313340465623360705481079593521172864289795473971265974148482),(15625,13196934888339944161178249375025300933536353179587553588081670679036),(15624,3045364572543327854154418336210853225786141585700405256783787523840),(15600,3045375368684027953516136700280267151860843304515296476638001356800),(15024,507564660646065089542122782788590423733899317332889589152622020162),(15000,3045377168067389676973249544972308264487195659432958732579039280320),(14999,2030219057234701707156874493982701079308501349144502414345697956158),(14975,2030226254576784012829069718988795055467943592279755816769892404160),(650,7105944835261991840311213143736795443117466236639479693042400034882),(649,1015141916828949763226451716110698073272008375494221453512715566400),(626,3552927433850682989134771869398061834090206903965391422665753246400),(625,16242391228216371422974063325095920891088924213326669862236281837434),(601,1015141916828949763226451716110698073272008375494221453512715566400),(25,10151510936758041144567870888988863674724688868779767140888913828158),(24,11674213916199900717178191994487844525484401473943667831676581950718),(1,5583238257850765115754218604662826899150109450206302846445863510082),(0,35531232960630643270864963891378980956374248159382347403164427152323)]
def codeData:List (List ℤ):=[[0,0,0,0,(-1),(-1),0,0,0,0,0,0],[0,0,0,0,0,(-25),(-25),0,0,0,0,0],[0,0,0,625,0,0,0,0,0,0,0,0],[0,0,(-625),0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,15625,0,0,0],[1,25,0,0,0,0,0,0,0,390625,0,0],[0,25,0,0,0,0,0,0,0,0,9765625,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,(-15625),0,0,0,0,390625,0,244140625],[0,0,0,0,0,(-390625),0,0,(-390625),0,9765625,0],[0,0,0,0,0,0,(-9765625),0,0,(-9765625),0,0],[0,0,0,0,0,0,0,0,(-244140625),0,0,0]]
def code (i j:Fin 12):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 12)×ℕ):=[((0,[0,1,4,5]),4095),((1,[0,1,2,5,6]),4095),((2,[1,2,3,6,7]),4095),((3,[2,3,7]),4095),((4,[0,4,5,8]),4095),((5,[0,1,4,5,6,8,9]),4095),((6,[1,2,5,6,7,9,10]),4094),((7,[2,3,6,7,10]),4092),((8,[4,5,8,9,11]),4080),((9,[5,6,8,9,10,11]),4064),((10,[6,7,9,10]),4032),((11,[8,9,11]),2816)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,4095)],[(1,4094),(2,4093),(16,4079),(32,4063)],[(3,4092),(5,4090),(6,4089),(17,4078),(18,4077),(20,4075),(33,4062),(34,4061),(36,4059),(48,4047),(65,4030),(66,4029),(80,4015),(96,3999)],[(7,4088),(11,4084),(13,4082),(14,4081),(19,4076),(21,4074),(22,4073),(25,4070),(26,4069),(28,4067),(35,4060),(37,4058),(38,4057),(41,4054),(42,4053),(44,4051),(50,4045),(52,4043),(56,4039),(67,4028),(69,4026),(70,4025),(73,4022),(74,4021),(81,4014),(82,4013),(84,4011),(88,4007),(97,3998),(98,3997),(100,3995),(104,3991),(112,3983),(131,3964),(133,3962),(134,3961),(145,3950),(146,3949),(148,3947),(161,3934),(162,3933),(164,3931),(176,3919),(193,3902),(194,3901),(208,3887),(224,3871)],[(15,4080),(23,4072),(27,4068),(29,4066),(30,4065),(39,4056),(43,4052),(45,4050),(46,4049),(54,4041),(58,4037),(60,4035),(71,4024),(75,4020),(77,4018),(78,4017),(85,4010),(86,4009),(89,4006),(90,4005),(92,4003),(101,3994),(102,3993),(105,3990),(106,3989),(108,3987),(116,3979),(120,3975),(135,3960),(139,3956),(141,3954),(142,3953),(147,3948),(149,3946),(150,3945),(153,3942),(154,3941),(156,3939),(163,3932),(165,3930),(166,3929),(169,3926),(170,3925),(172,3923),(178,3917),(180,3915),(184,3911),(195,3900),(197,3898),(198,3897),(201,3894),(202,3893),(209,3886),(210,3885),(212,3883),(216,3879),(225,3870),(226,3869),(228,3867),(232,3863),(240,3855)],[(31,4064),(47,4048),(55,4040),(59,4036),(61,4034),(62,4033),(79,4016),(87,4008),(91,4004),(93,4002),(94,4001),(103,3992),(107,3988),(109,3986),(110,3985),(117,3978),(118,3977),(121,3974),(122,3973),(124,3971),(143,3952),(151,3944),(155,3940),(157,3938),(158,3937),(167,3928),(171,3924),(173,3922),(174,3921),(179,3916),(181,3914),(182,3913),(185,3910),(186,3909),(188,3907),(199,3896),(203,3892),(211,3884),(213,3882),(214,3881),(217,3878),(218,3877),(227,3868),(229,3866),(230,3865),(233,3862),(234,3861),(241,3854),(242,3853),(244,3851),(248,3847),(271,3824),(279,3816),(283,3812),(285,3810),(286,3809),(295,3800),(299,3796),(301,3794),(302,3793),(310,3785),(314,3781),(316,3779),(327,3768),(331,3764),(333,3762),(334,3761),(341,3754),(342,3753),(345,3750),(346,3749),(348,3747),(357,3738),(358,3737),(361,3734),(362,3733),(364,3731),(372,3723),(376,3719),(391,3704),(395,3700),(397,3698),(398,3697),(403,3692),(405,3690),(406,3689),(409,3686),(410,3685),(412,3683),(419,3676),(421,3674),(422,3673),(425,3670),(426,3669),(428,3667),(434,3661),(436,3659),(440,3655),(451,3644),(453,3642),(454,3641),(457,3638),(458,3637),(465,3630),(466,3629),(468,3627),(472,3623),(481,3614),(482,3613),(484,3611),(488,3607),(496,3599)],[(63,4032),(95,4000),(111,3984),(119,3976),(123,3972),(125,3970),(126,3969),(159,3936),(175,3920),(183,3912),(187,3908),(189,3906),(190,3905),(207,3888),(215,3880),(219,3876),(221,3874),(222,3873),(231,3864),(235,3860),(237,3858),(238,3857),(243,3852),(245,3850),(246,3849),(249,3846),(250,3845),(252,3843),(287,3808),(303,3792),(311,3784),(315,3780),(317,3778),(318,3777),(335,3760),(343,3752),(347,3748),(349,3746),(350,3745),(359,3736),(363,3732),(365,3730),(366,3729),(373,3722),(374,3721),(377,3718),(378,3717),(380,3715),(399,3696),(407,3688),(411,3684),(413,3682),(414,3681),(423,3672),(427,3668),(429,3666),(430,3665),(435,3660),(437,3658),(438,3657),(441,3654),(442,3653),(444,3651),(455,3640),(459,3636),(461,3634),(462,3633),(467,3628),(469,3626),(470,3625),(473,3622),(474,3621),(476,3619),(483,3612),(485,3610),(486,3609),(489,3606),(490,3605),(492,3603),(497,3598),(498,3597),(500,3595),(504,3591),(543,3552),(559,3536),(567,3528),(571,3524),(573,3522),(574,3521),(591,3504),(599,3496),(603,3492),(605,3490),(606,3489),(615,3480),(619,3476),(621,3474),(622,3473),(629,3466),(630,3465),(633,3462),(634,3461),(636,3459),(655,3440),(663,3432),(667,3428),(669,3426),(670,3425),(679,3416),(683,3412),(685,3410),(686,3409),(691,3404),(693,3402),(694,3401),(697,3398),(698,3397),(700,3395),(711,3384),(715,3380),(723,3372),(725,3370),(726,3369),(729,3366),(730,3365),(739,3356),(741,3354),(742,3353),(745,3350),(746,3349),(753,3342),(754,3341),(756,3339),(760,3335),(783,3312),(791,3304),(795,3300),(797,3298),(798,3297),(807,3288),(811,3284),(813,3282),(814,3281),(822,3273),(826,3269),(828,3267),(839,3256),(843,3252),(845,3250),(846,3249),(853,3242),(854,3241),(857,3238),(858,3237),(860,3235),(869,3226),(870,3225),(873,3222),(874,3221),(876,3219),(884,3211),(888,3207),(903,3192),(907,3188),(909,3186),(910,3185),(915,3180),(917,3178),(918,3177),(921,3174),(922,3173),(924,3171),(931,3164),(933,3162),(934,3161),(937,3158),(938,3157),(940,3155),(946,3149),(948,3147),(952,3143),(963,3132),(965,3130),(966,3129),(969,3126),(970,3125),(977,3118),(978,3117),(980,3115),(984,3111),(993,3102),(994,3101),(996,3099),(1000,3095),(1008,3087)],[(127,3968),(191,3904),(223,3872),(239,3856),(247,3848),(251,3844),(253,3842),(319,3776),(351,3744),(367,3728),(375,3720),(379,3716),(381,3714),(415,3680),(431,3664),(439,3656),(443,3652),(445,3650),(463,3632),(471,3624),(475,3620),(477,3618),(487,3608),(491,3604),(493,3602),(499,3596),(501,3594),(505,3590),(575,3520),(607,3488),(623,3472),(631,3464),(635,3460),(637,3458),(671,3424),(687,3408),(695,3400),(699,3396),(701,3394),(719,3376),(727,3368),(731,3364),(733,3362),(743,3352),(747,3348),(749,3346),(755,3340),(757,3338),(761,3334),(799,3296),(815,3280),(823,3272),(827,3268),(829,3266),(847,3248),(855,3240),(859,3236),(861,3234),(871,3224),(875,3220),(877,3218),(885,3210),(889,3206),(911,3184),(919,3176),(923,3172),(925,3170),(935,3160),(939,3156),(941,3154),(947,3148),(949,3146),(953,3142),(967,3128),(971,3124),(973,3122),(979,3116),(981,3114),(985,3110),(995,3100),(997,3098),(1001,3094),(1009,3086),(1087,3008),(1119,2976),(1135,2960),(1143,2952),(1147,2948),(1149,2946),(1183,2912),(1199,2896),(1207,2888),(1211,2884),(1213,2882),(1231,2864),(1239,2856),(1243,2852),(1245,2850),(1255,2840),(1259,2836),(1261,2834),(1267,2828),(1269,2826),(1273,2822),(1311,2784),(1327,2768),(1335,2760),(1339,2756),(1341,2754),(1359,2736),(1367,2728),(1371,2724),(1373,2722),(1383,2712),(1387,2708),(1389,2706),(1397,2698),(1401,2694),(1423,2672),(1431,2664),(1435,2660),(1437,2658),(1447,2648),(1451,2644),(1453,2642),(1459,2636),(1461,2634),(1465,2630),(1479,2616),(1483,2612),(1485,2610),(1491,2604),(1493,2602),(1497,2598),(1507,2588),(1509,2586),(1513,2582),(1521,2574),(1567,2528),(1583,2512),(1591,2504),(1595,2500),(1597,2498),(1615,2480),(1623,2472),(1627,2468),(1629,2466),(1639,2456),(1643,2452),(1645,2450),(1653,2442),(1657,2438),(1679,2416),(1687,2408),(1691,2404),(1693,2402),(1703,2392),(1707,2388),(1709,2386),(1715,2380),(1717,2378),(1721,2374),(1735,2360),(1739,2356),(1747,2348),(1749,2346),(1753,2342),(1763,2332),(1765,2330),(1769,2326),(1777,2318),(1807,2288),(1815,2280),(1819,2276),(1821,2274),(1831,2264),(1835,2260),(1837,2258),(1863,2232),(1867,2228),(1869,2226),(1877,2218),(1881,2214),(1893,2202),(1897,2198),(1927,2168),(1931,2164),(1933,2162),(1939,2156),(1941,2154),(1945,2150),(1955,2140),(1957,2138),(1961,2134),(1987,2108),(1989,2106),(1993,2102),(2001,2094),(2017,2078)],[(255,3840),(383,3712),(447,3648),(479,3616),(495,3600),(503,3592),(507,3588),(639,3456),(703,3392),(735,3360),(751,3344),(759,3336),(763,3332),(831,3264),(863,3232),(879,3216),(887,3208),(891,3204),(927,3168),(943,3152),(951,3144),(955,3140),(975,3120),(983,3112),(987,3108),(999,3096),(1003,3092),(1011,3084),(1151,2944),(1215,2880),(1247,2848),(1263,2832),(1271,2824),(1275,2820),(1343,2752),(1375,2720),(1391,2704),(1399,2696),(1403,2692),(1439,2656),(1455,2640),(1463,2632),(1467,2628),(1487,2608),(1495,2600),(1499,2596),(1511,2584),(1515,2580),(1523,2572),(1599,2496),(1631,2464),(1647,2448),(1655,2440),(1659,2436),(1695,2400),(1711,2384),(1719,2376),(1723,2372),(1743,2352),(1751,2344),(1755,2340),(1767,2328),(1771,2324),(1779,2316),(1823,2272),(1839,2256),(1847,2248),(1851,2244),(1871,2224),(1879,2216),(1883,2212),(1895,2200),(1899,2196),(1935,2160),(1943,2152),(1947,2148),(1959,2136),(1963,2132),(1971,2124),(1991,2104),(1995,2100),(2003,2092),(2019,2076)],[(511,3584),(767,3328),(895,3200),(959,3136),(991,3104),(1007,3088),(1279,2816),(1407,2688),(1471,2624),(1503,2592),(1519,2576),(1663,2432),(1727,2368),(1759,2336),(1775,2320),(1855,2240),(1887,2208),(1903,2192),(1951,2144),(1967,2128),(1999,2096),(2303,1792),(2431,1664),(2495,1600),(2527,1568),(2543,1552),(2687,1408),(2751,1344),(2783,1312),(2799,1296),(2879,1216),(2911,1184),(2927,1168),(2975,1120),(2991,1104),(3023,1072),(3199,896),(3263,832),(3295,800),(3311,784),(3391,704),(3423,672),(3439,656),(3487,608),(3503,592),(3535,560),(3647,448),(3679,416),(3695,400),(3743,352),(3759,336),(3791,304),(3871,224),(3887,208),(3919,176),(3983,112)],[(1023,3072),(1535,2560),(1791,2304),(1919,2176),(1983,2112),(2015,2080),(2559,1536),(2815,1280),(2943,1152),(3007,1088),(3039,1056),(3327,768),(3455,640),(3519,576),(3551,544),(3711,384),(3775,320),(3807,288),(3903,192),(3935,160),(3999,96)],[(2047,2048),(3071,1024),(3583,512),(3839,256),(3967,128),(4031,64)],[(4095,0)]]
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
  let θ':Fin 25→Fin 25→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 25) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 25) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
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
end SevenPatch24
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch25
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(1,(-1)),(1,0),(1,1),(2,0)}
def sites:Fin 25→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),(0,(-2),false),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true),(2,(-1),false),(2,(-1),true),(2,0,true)]
def lidx:Fin 13→Fin 25:=![2,4,6,9,11,13,14,16,18,20,21,23,24]
def ridx:Fin 12→Fin 25:=![0,1,3,5,7,8,10,12,15,17,19,22]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 12):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 12)):=[[0,1],[1,2],[2,3],[0,4,5],[1,5,6],[2,6,7],[3,7],[4,8],[5,8,9],[6,9,10],[7,10],[9,11],[10,11]]
def E (i:Fin 13) (j:Fin 12):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 12):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 12)):=[[0,1,4,5],[0,1,2,5,6],[1,2,3,6,7],[2,3,7],[0,4,5,8],[0,1,4,5,6,8,9],[1,2,5,6,7,9,10],[2,3,6,7,10],[4,5,8,9],[5,6,8,9,10,11],[6,7,9,10,11],[9,10,11]]
def opts (i:Fin 12):List (Fin 12):=go[i.val]?.getD []
def A (i j:Fin 12):Prop:=i≠j∧j∈opts i
instance (i j:Fin 12):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,0,0,0,3,3,0,0,0,0,0,0],[0,0,1,0,0,4,4,0,0,0,0,0],[0,1,0,2,0,0,5,5,0,0,0,0],[0,0,2,0,0,0,0,6,0,0,0,0],[3,0,0,0,0,3,0,0,7,0,0,0],[3,4,0,0,3,0,4,0,8,8,0,0],[0,4,5,0,0,4,0,5,0,9,9,0],[0,0,5,6,0,0,5,0,0,0,10,0],[0,0,0,0,7,8,0,0,0,8,0,0],[0,0,0,0,0,8,9,0,8,0,9,11],[0,0,0,0,0,0,9,10,0,9,0,12],[0,0,0,0,0,0,0,0,0,11,12,0]]
def via (i j:Fin 12):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 12):ℕ:=([2,3,3,2,2,3,3,3,2,3,3,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 25×Fin 25):=[(0,9),(1,11),(5,6),(15,16),(17,18),(19,20),(22,23)]
def pathList:List (List (Fin 25×Fin 25)) :=[[(12,13),(13,3),(3,4),(4,1),(1,2),(2,0)],[(12,13),(13,3),(3,4),(4,1)],[(12,13),(13,3),(3,4),(4,1),(1,2)],[(12,13),(13,3)],[(12,13),(13,3),(3,4)],[(12,14),(14,5)],[(12,13),(13,3),(3,6)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7)],[(12,13),(13,10),(10,11),(11,8)],[(12,13),(13,10),(10,11),(11,8),(8,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,14)],[(12,13),(13,10),(10,11),(11,8),(8,18),(18,15)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7),(7,16)],[(12,13),(13,10),(10,20),(20,17)],[(12,13),(13,10),(10,11),(11,8),(8,18)],[(12,21),(21,19)],[(12,13),(13,10),(10,20)],[(12,21)],[(12,21),(21,19),(19,24),(24,22)],[(12,13),(13,10),(10,20),(20,17),(17,23)],[(12,21),(21,19),(19,24)]]
def paths (i:Fin 25):List (Fin 25×Fin 25):=pathList[i.val]?.getD []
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
lemma deg_count:∀ i:Fin 12,(Finset.univ.filter (fun x:Fin 13=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(244531250,10156250,234375000,2),(10156225,390625,9765600,2),(9764975,(-650),9765625,2),(406274,15649,390625,2),(390624,(-25),390649,2)],[(244531250,10156250,234375000,22),(10156225,390625,9765600,18),(9764975,(-650),9765625,24),(406274,15649,390625,24),(390624,(-25),390649,20)],[(244546875,10171875,234375000,2),(244531274,10156250,234375024,2),(244531250,10156250,234375000,90),(244531249,9765649,234765600,2),(244530625,10156250,234374375,2),(244530600,10155625,234374975,2),(244139975,9765600,234374375,2),(234781274,406250,234375024,2),(234765624,390649,234374975,2),(10171899,406250,9765649,2),(10171874,406250,9765624,2),(10171850,406250,9765600,2),(10156225,390625,9765600,60),(10155624,390000,9765624,2),(9764999,(-650),9765649,2),(9764975,(-650),9765625,104),(406274,15649,390625,104),(390624,(-25),390649,74),(389999,(-9765601),10155600,2)],[(244546875,9781250,234765625,14),(244531274,9765649,234765625,12),(244531250,9765625,234765625,168),(244531249,9765600,234765649,12),(244530625,9765000,234765625,14),(244530600,10155625,234374975,14),(244139975,9765000,234374975,16),(234781274,406250,234375024,16),(234765624,(-1),234765625,12),(10171899,406250,9765649,12),(10171874,406225,9765649,12),(10171850,406250,9765600,10),(10156225,390625,9765600,90),(10155624,(-1),10155625,12),(9780600,15600,9765000,2),(9764999,(-650),9765649,14),(9764975,(-650),9765625,200),(9749350,(-15650),9765000,2),(406899,649,406250,2),(406274,15649,390625,198),(405649,15649,390000,2),(390624,(-1),390625,124),(389999,(-1),390000,12)],[(244546875,406250,244140625,30),(244546250,406250,244140000,2),(244546249,405625,244140624,2),(244546225,406225,244140000,2),(244531274,390649,244140625,22),(244531250,390625,244140625,140),(244531249,9765600,234765649,24),(244530649,390649,244140000,2),(244530625,390625,244140000,30),(244530600,390600,244140000,32),(244139999,(-1),244140000,2),(244139975,(-650),244140625,38),(234781274,390649,234390625,36),(234765624,(-1),234765625,22),(234764999,(-626),234765625,2),(10171899,390649,9781250,22),(10171874,406225,9765649,24),(10171850,406250,9765600,16),(10171274,390649,9780625,2),(10156225,390625,9765600,56),(10155624,(-626),10156250,24),(9780624,15624,9765000,2),(9780600,15600,9765000,8),(9764999,(-1),9765000,30),(9764975,(-650),9765625,168),(9749350,(-15650),9765000,8),(406899,649,406250,8),(406274,15649,390625,158),(405649,15000,390649,8),(390624,(-1),390625,90),(389999,(-650),390649,22)],[(244546875,406250,244140625,20),(244546250,9765000,234781250,6),(244546249,10155600,234390649,8),(244546225,10155600,234390625,6),(244531274,390649,244140625,12),(244531250,10156250,234375000,35),(244531250,390625,244140625,7),(244531249,9765624,234765625,16),(244530649,10155649,234375000,4),(244530625,390625,244140000,20),(244530600,390000,244140600,26),(244155600,14975,244140625,2),(244139999,9765624,234374375,5),(244139999,14999,244125000,1),(244139975,(-25),244140000,28),(244124350,9749351,234374999,2),(234781899,(-9765000),244546899,2),(234781274,15625,234765649,20),(234780649,15625,234765024,2),(234765624,(-1),234765625,12),(234764999,405624,234359375,4),(10171899,390649,9781250,12),(10171874,406249,9765625,2),(10171874,406225,9765649,14),(10171850,15600,10156250,8),(10171274,24,10171250,4),(10156225,390625,9765600,8),(10155624,(-1),10155625,16),(9780624,(-626),9781250,6),(9780600,(-234375650),244156250,8),(9764999,(-650),9765649,20),(9764975,(-650),9765625,52),(9749350,(-626),9749976,8),(406899,24,406875,6),(406274,24,406250,40),(405649,(-234359351),234765000,6),(390624,649,389975,20),(389999,(-626),390625,12)],[(244546875,10156250,234390625,2),(244546250,10155625,234390625,2),(244546249,406249,244140000,4),(244546225,406225,244140000,1),(244546225,405625,244140600,3),(244531250,390625,244140625,2),(244530625,10171250,234359375,2),(244530600,390600,244140000,4),(244155624,9781249,234374375,2),(244155600,9765000,234390600,2),(244139999,(-625),244140624,2),(244139975,(-16275),244156250,4),(244124350,9765000,234359350,2),(9780624,14999,9765625,2),(9780600,(-650),9781250,2),(9764999,15624,9749375,2),(9764975,(-16275),9781250,1),(9764975,(-25),9765000,3),(9749350,(-234375025),244124375,2)]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 13):∀ a∈as k.val,SevenLoss.splitOK 12 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 140449 13 [(244546899,5154724229705131238984119863089633325620600256506982341103600),(244546875,(-482667185244563503803333704607129246141547151416296631200680225400)),(244546874,965312033303901804332284677692117900760667055423792651518333061598),(244546850,965308596831276861583684915579908246106579134903200622031771620000),(244546274,1718233254017527868373880262477830467200522453369427047079798),(244546250,(-482655157526148520974822727842232232890714677672064087011276699798)),(244546249,(-965306878579672099201045693572254811127341434823536144535991957998)),(244546225,(-965305160346418081673177319691992333296874234301082775108944878200)),(244531274,(-10309466810220445871754757243578271594773664568066693623863600)),(244531250,(-482686086146789296486761619855518185218954891587414852633239354802)),(244531249,(-13745939435163194471516869453232925682694185160096180185305198)),(244531225,965325779316740208260563910426970688611074969262690596070967501800),(244530649,(-3436472624942748599762112209654654087920520592029486561441598)),(244530625,(-482667185244563503803333704607129246141547151416296631200680225400)),(244530624,10309430108665407707120112335222117880741643301905895949624996),(244530600,(-965322342770712024778156432449361479032261829088360718211956925198)),(244156274,1447956881399941659899400285422014911533500991452554832633660136400),(244156250,1930629221368734868833972974149007247308373763469107970816681465400),(244156249,965301723873793138924577557579782678642786313780490745622383436602),(244156225,965305160346418081673177319691992333296874234301082775108944878200),(244155649,482650002820269560698354591849760100406159556629018688097668178402),(244155625,965306878579672099201045693572254811127341434823536144535991957998),(244155624,(-482650002820269560698354591849760100406159556629018688097668178402)),(244155600,(-482651721053523578226222965730022578236626757151472057524715258200)),(244140649,1447972345590981585476511024299121579438421385717379406309625103600),(244140625,7240002625118677882996497866430503762292742813718605689683101327602),(244140624,965312033303901804332284677692117900760667055423792651518333061598),(244140601,1447972345590981585476511024299121579438421385717379406309625103600),(244140600,1930651558596778730825484739633450178451138750892909504567160107200),(244140024,482655157526148520974822727842232232890714677672064087011276699798),(244140000,4343944528737452160714191656277377017246971745257722077097960356402),(244139999,(-482655157526148520974822727842232232890714677672064087011276699798)),(244139976,482655157526148520974822727842232232890714677672064087011276699798),(244139975,(-965324061022316787160795654457014914011499529168025195707736587200)),(244125000,1930629221368734868833972974149007247308373763469107970816681465400),(244124976,1447956881399941659899400285422014911533500991452554832633660136400),(244124975,965305160346418081673177319691992333296874234301082775108944878200),(244124375,965306878579672099201045693572254811127341434823536144535991957998),(244124351,482650002820269560698354591849760100406159556629018688097668178402),(244124350,(-482651721053523578226222965730022578236626757151472057524715258200)),(234781899,(-1718233254017527868373880262477830467200522453369427047079798)),(234781875,482655157526148520974822727842232232890714677672064087011276699798),(234781274,(-17182442644687959749960884760102884158094344489051171744629202)),(234781250,2413315307368717291880218682128369769938597981788614106281278891002),(234781249,1447962036124171365030639269541878001166826612052811339616001240000),(234781225,1447962036124171365030639269541878001166826612052811339616001240000),(234780649,(-1718233254017527868373880262477830467200522453369427047079798)),(234780625,482655157526148520974822727842232232890714677672064087011276699798),(234780624,482651721053523578226222965730022578236626757151472057524715258200),(234780600,482651721053523578226222965730022578236626757151472057524715258200),(234766274,3436472624942748599762112209654654087920520592029486561441598),(234766250,482667185244563503803333704607129246141547151416296631200680225400),(234765649,34364946458844820022742249339944393597461168034077939882167402),(234765625,2413392629186407611542058947939486673518776223759816001407881925802),(234765624,(-10309466810220445871754757243578271594773664568066693623863600)),(234765600,1447987809837074006932658630914236845119296500078730720289306623600),(234765024,3436472624942748599762112209654654087920520592029486561441598),(234765000,482667185244563503803333704607129246141547151416296631200680225400),(234764999,(-3436472624942748599762112209654654087920520592029486561441598)),(234764975,482660312250378226106061711962095322524040298272320593993617803398),(234391275,482651721053523578226222965730022578236626757151472057524715258200),(234391274,1718233254017527868373880262477830467200522453369427047079798),(234391250,482658594017124208578193338081832844693573097749867224566570723600),(234390650,1447962036124171365030639269541878001166826612052811339616001240000),(234390649,1930634376092964573965211958268870336941699384069364477799022569000),(234390625,4826640924448922832242990932590449718133813870621232659595991380202),(234390624,1447956881399941659899400285422014911533500991452554832633660136400),(234390600,1447962036124171365030639269541878001166826612052811339616001240000),(234390024,1718233254017527868373880262477830467200522453369427047079798),(234390000,482658594017124208578193338081832844693573097749867224566570723600),(234389999,482650002820269560698354591849760100406159556629018688097668178402),(234389975,482651721053523578226222965730022578236626757151472057524715258200),(234375650,965324061022316787160795654457014914011499529168025195707736587200),(234375649,1718251604762382639222007653434979237700079664477495779662002),(234375626,482655157526148520974822727842232232890714677672064087011276699798),(234375625,965351553255969937358392852282695890926327302592785777578040305802),(234375601,1718251604762382639222007653434979237700079664477495779662002),(234375025,2895985929287765107751704928461872931098918447089938224440879040000),(234375024,1930654995283496880055545115135530351625529044859462808962345331000),(234375001,1447972345590981585476511024299121579438421385717379406309625103600),(234375000,13514956113955558408294872392149605047041160940773028863919522586794),(234374999,1447972345590981585476511024299121579438421385717379406309625103600),(234374976,1930654995283496880055545115135530351625529044859462808962345331000),(234374975,2895985929287765107751704928461872931098918447089938224440879040000),(234374399,1718251604762382639222007653434979237700079664477495779662002),(234374375,965351553255969937358392852282695890926327302592785777578040305802),(234374374,482655157526148520974822727842232232890714677672064087011276699798),(234374351,1718251604762382639222007653434979237700079664477495779662002),(234374350,965324061022316787160795654457014914011499529168025195707736587200),(234360025,482651721053523578226222965730022578236626757151472057524715258200),(234360001,482650002820269560698354591849760100406159556629018688097668178402),(234360000,482658594017124208578193338081832844693573097749867224566570723600),(234359976,1718233254017527868373880262477830467200522453369427047079798),(234359400,1447962036124171365030639269541878001166826612052811339616001240000),(234359376,1447956881399941659899400285422014911533500991452554832633660136400),(234359375,4826640924448922832242990932590449718133813870621232659595991380202),(234359351,1930634376092964573965211958268870336941699384069364477799022569000),(234359350,1447962036124171365030639269541878001166826612052811339616001240000),(234358750,482658594017124208578193338081832844693573097749867224566570723600),(234358726,1718233254017527868373880262477830467200522453369427047079798),(234358725,482651721053523578226222965730022578236626757151472057524715258200),(10171899,(-10309466810220445871754757243578271594773664568066693623863600)),(10171875,965336088783550428706435665184214266882669742927258662764591365400),(10171874,(-13745939435163194471516869453232925682694185160096180185305198)),(10171850,(-6872981951440535364158869327665461889873062450219770797121800)),(10171274,(-3436472624942748599762112209654654087920520592029486561441598)),(10171250,965312033303901804332284677692117900760667055423792651518333061598),(10171249,965312033303901804332284677692117900760667055423792651518333061598),(10171225,965308596831276861583684915579908246106579134903200622031771620000),(10156274,20618970322126587386590734978355314200734961607820962022623600),(10156250,965373890655289196390753229001207768407234056151563646700419853002),(10156249,13745988370686052022431865650689852310861899157601191225501800),(10156225,(-6873104290465442144823300698387435226338779413066800929454802)),(10155649,6872957483722659107358000125567463792821122709876409388183398),(10155625,965336088783550428706435665184214266882669742927258662764591365400),(10155624,(-13745939435163194471516869453232925682694185160096180185305198)),(10155600,965325779316740208260563910426970688611074969262690596070967501800),(9781274,1447972345590981585476511024299121579438421385717379406309625103600),(9781250,1930649840504214679045269263277658664216248704162679561676287674600),(9781249,965312033303901804332284677692117900760667055423792651518333061598),(9781225,965315469813228302119049074449235911568469007965650841802568741800),(9780649,482655157526148520974822727842232232890714677672064087011276699798),(9780625,965317188064833064501688296456889346547706708045315319298348403802),(9780624,(-482655157526148520974822727842232232890714677672064087011276699798)),(9780600,(-482656875777753283357461949849885667869952377751728564507056361800)),(9765649,1448008428917501321264918052304879664251216720675775570845196280000),(9765625,8205495077722185354403044866381915812989380563076973079558434159798),(9765624,965336088783550428706435665184214266882669742927258662764591365400),(9765601,1448008428917501321264918052304879664251216720675775570845196280000),(9765600,1930692797063481466165182729994024056603127450354769365019682369402),(9765024,482667185244563503803333704607129246141547151416296631200680225400),(9765000,5309347630037040372260505530909137671031899162223578338193114478602),(9764999,(-482667185244563503803333704607129246141547151416296631200680225400)),(9764976,482667185244563503803333704607129246141547151416296631200680225400),(9764975,(-965344680218966000943991825675359627688482709433808817503526631202)),(9750000,1930649840504214679045269263277658664216248704162679561676287674600),(9749976,1447972345590981585476511024299121579438421385717379406309625103600),(9749975,965315469813228302119049074449235911568469007965650841802568741800),(9749375,965317188064833064501688296456889346547706708045315319298348403802),(9749351,482655157526148520974822727842232232890714677672064087011276699798),(9749350,(-482656875777753283357461949849885667869952377751728564507056361800)),(406899,(-5154724229705131238984119863089633325620600256506982341103600)),(406875,1447972345590981585476511024299121579438421385717379406309625103600),(406274,(-34365148318214139575521863504204758282854532469535412240649402)),(406250,4344016695830912775244792937968630831193824366628667465242222287602),(406249,2413292970183492088605835950606229178416170734379813495398251501800),(406225,2413292970183492088605835950606229178416170734379813495398251501800),(405649,(-5154724229705131238984119863089633325620600256506982341103600)),(405625,1447972345590981585476511024299121579438421385717379406309625103600),(405624,1447962036124171365030639269541878001166826612052811339616001240000),(405600,1447962036124171365030639269541878001166826612052811339616001240000),(391274,10309466810220445871754757243578271594773664568066693623863600),(391250,1448008428917501321264918052304879664251216720675775570845196280000),(390649,68730418976302462448739964879898928079307485917901185342007602),(390625,4344162749468373427316788724905037037229473999990835580959080457998),(390624,(-17182607802371583659659278433164477832300076452821069328214802)),(390600,2413335926779460561421392498543085769574060668204374986316421093002),(390024,10309466810220445871754757243578271594773664568066693623863600),(390000,1448008428917501321264918052304879664251216720675775570845196280000),(389999,(-10309466810220445871754757243578271594773664568066693623863600)),(389975,1447987809837074006932658630914236845119296500078730720289306623600),(16275,2413280942422258447060195939879029825545000520620580028341396723600),(16274,482668903496168266185972926614782681120784851495961108696459887402),(16250,3378642805145038604864460546918969294742922596877933872613060893002),(15650,4343947965411936472782344198003750932265745059142749564056880280000),(15649,7722693866044749380493535338143893634920978046002803789602398338804),(15625,17376243767043713414237347162325861101858140481989719985610335928392),(15624,4343932501019037177885680679512480003996139271513489532908556830800),(15600,4343947965411936472782344198003750932265745059142749564056880280000),(15024,482668903496168266185972926614782681120784851495961108696459887402),(15000,3378642805145038604864460546918969294742922596877933872613060893002),(14999,2413272351176468406980284725226342466948255967396939513638554639596),(14975,2413280942422258447060195939879029825545000520620580028341396723600),(650,4826690754240936278719649794541734604157003252007794720957116460402),(649,482684367931886219799765479068355949010728379140222062712234589200),(626,2413315307368717291880218682128369769938597981788614106281278891002),(625,10618913481979465883399760472653581930276785672929775044579179439192),(601,482684367931886219799765479068355949010728379140222062712234589200),(25,8688138207456515259842648421448494924965257313390633753584114539798),(24,7722893186723706739365469891092905606095047741388800110166478399596),(1,4344016695830912775244792937968630831193824366628667465242222287602),(0,27996054204401319923785309179777027635001896590284567796043990664406)]
def codeData:List (List ℤ):=[[0,0,0,0,(-1),(-1),0,0,0,0,0,0],[0,0,0,0,0,(-25),(-25),0,0,0,0,0],[0,0,0,625,0,0,0,0,0,0,0,0],[0,0,(-625),0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,15625,0,0,0],[1,25,0,0,0,0,0,0,0,390625,0,0],[0,25,0,0,0,0,0,0,0,0,9765625,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,(-15625),0,0,0,0,390625,0,0],[0,0,0,0,0,(-390625),0,0,(-390625),0,9765625,244140625],[0,0,0,0,0,0,(-9765625),0,0,(-9765625),0,0],[0,0,0,0,0,0,0,0,0,(-244140625),0,0]]
def code (i j:Fin 12):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 12)×ℕ):=[((0,[0,1,4,5]),4095),((1,[0,1,2,5,6]),4095),((2,[1,2,3,6,7]),4095),((3,[2,3,7]),4095),((4,[0,4,5,8]),4095),((5,[0,1,4,5,6,8,9]),4095),((6,[1,2,5,6,7,9,10]),4094),((7,[2,3,6,7,10]),4092),((8,[4,5,8,9]),4080),((9,[5,6,8,9,10,11]),4064),((10,[6,7,9,10,11]),3776),((11,[9,10,11]),3584)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,4095)],[(1,4094),(2,4093),(16,4079),(32,4063)],[(3,4092),(5,4090),(6,4089),(17,4078),(18,4077),(20,4075),(33,4062),(34,4061),(36,4059),(48,4047),(65,4030),(66,4029),(80,4015),(96,3999)],[(7,4088),(11,4084),(13,4082),(14,4081),(19,4076),(21,4074),(22,4073),(25,4070),(26,4069),(28,4067),(35,4060),(37,4058),(38,4057),(41,4054),(42,4053),(44,4051),(50,4045),(52,4043),(56,4039),(67,4028),(69,4026),(70,4025),(73,4022),(74,4021),(81,4014),(82,4013),(84,4011),(88,4007),(97,3998),(98,3997),(100,3995),(104,3991),(112,3983),(131,3964),(133,3962),(134,3961),(145,3950),(146,3949),(148,3947),(161,3934),(162,3933),(164,3931),(176,3919),(193,3902),(194,3901),(208,3887),(224,3871)],[(15,4080),(23,4072),(27,4068),(29,4066),(30,4065),(39,4056),(43,4052),(45,4050),(46,4049),(54,4041),(58,4037),(60,4035),(71,4024),(75,4020),(77,4018),(78,4017),(85,4010),(86,4009),(89,4006),(90,4005),(92,4003),(101,3994),(102,3993),(105,3990),(106,3989),(108,3987),(116,3979),(120,3975),(135,3960),(139,3956),(141,3954),(142,3953),(147,3948),(149,3946),(150,3945),(153,3942),(154,3941),(156,3939),(163,3932),(165,3930),(166,3929),(169,3926),(170,3925),(172,3923),(178,3917),(180,3915),(184,3911),(195,3900),(197,3898),(198,3897),(201,3894),(202,3893),(209,3886),(210,3885),(212,3883),(216,3879),(225,3870),(226,3869),(228,3867),(232,3863),(240,3855)],[(31,4064),(47,4048),(55,4040),(59,4036),(61,4034),(62,4033),(79,4016),(87,4008),(91,4004),(93,4002),(94,4001),(103,3992),(107,3988),(109,3986),(110,3985),(117,3978),(118,3977),(121,3974),(122,3973),(124,3971),(143,3952),(151,3944),(155,3940),(157,3938),(158,3937),(167,3928),(171,3924),(173,3922),(174,3921),(179,3916),(181,3914),(182,3913),(185,3910),(186,3909),(188,3907),(199,3896),(203,3892),(211,3884),(213,3882),(214,3881),(217,3878),(218,3877),(227,3868),(229,3866),(230,3865),(233,3862),(234,3861),(241,3854),(242,3853),(244,3851),(248,3847),(271,3824),(279,3816),(283,3812),(285,3810),(286,3809),(295,3800),(299,3796),(301,3794),(302,3793),(310,3785),(314,3781),(316,3779),(327,3768),(331,3764),(333,3762),(334,3761),(341,3754),(342,3753),(345,3750),(346,3749),(348,3747),(357,3738),(358,3737),(361,3734),(362,3733),(364,3731),(372,3723),(376,3719),(391,3704),(395,3700),(397,3698),(398,3697),(403,3692),(405,3690),(406,3689),(409,3686),(410,3685),(412,3683),(419,3676),(421,3674),(422,3673),(425,3670),(426,3669),(428,3667),(434,3661),(436,3659),(440,3655),(451,3644),(453,3642),(454,3641),(457,3638),(458,3637),(465,3630),(466,3629),(468,3627),(472,3623),(481,3614),(482,3613),(484,3611),(488,3607),(496,3599)],[(63,4032),(95,4000),(111,3984),(119,3976),(123,3972),(125,3970),(126,3969),(159,3936),(175,3920),(183,3912),(187,3908),(189,3906),(190,3905),(207,3888),(215,3880),(219,3876),(221,3874),(222,3873),(231,3864),(235,3860),(237,3858),(238,3857),(243,3852),(245,3850),(246,3849),(249,3846),(250,3845),(252,3843),(287,3808),(303,3792),(311,3784),(315,3780),(317,3778),(318,3777),(335,3760),(343,3752),(347,3748),(349,3746),(350,3745),(359,3736),(363,3732),(365,3730),(366,3729),(373,3722),(374,3721),(377,3718),(378,3717),(380,3715),(399,3696),(407,3688),(411,3684),(413,3682),(414,3681),(423,3672),(427,3668),(429,3666),(430,3665),(435,3660),(437,3658),(438,3657),(441,3654),(442,3653),(444,3651),(455,3640),(459,3636),(461,3634),(462,3633),(467,3628),(469,3626),(470,3625),(473,3622),(474,3621),(476,3619),(483,3612),(485,3610),(486,3609),(489,3606),(490,3605),(492,3603),(497,3598),(498,3597),(500,3595),(504,3591),(543,3552),(559,3536),(567,3528),(571,3524),(573,3522),(574,3521),(591,3504),(599,3496),(603,3492),(605,3490),(606,3489),(615,3480),(619,3476),(621,3474),(622,3473),(629,3466),(630,3465),(633,3462),(634,3461),(636,3459),(655,3440),(663,3432),(667,3428),(669,3426),(670,3425),(679,3416),(683,3412),(685,3410),(686,3409),(691,3404),(693,3402),(694,3401),(697,3398),(698,3397),(700,3395),(711,3384),(715,3380),(723,3372),(725,3370),(726,3369),(729,3366),(730,3365),(739,3356),(741,3354),(742,3353),(745,3350),(746,3349),(753,3342),(754,3341),(756,3339),(760,3335),(783,3312),(791,3304),(795,3300),(797,3298),(798,3297),(807,3288),(811,3284),(813,3282),(814,3281),(822,3273),(826,3269),(828,3267),(839,3256),(843,3252),(845,3250),(846,3249),(853,3242),(854,3241),(857,3238),(858,3237),(860,3235),(869,3226),(870,3225),(873,3222),(874,3221),(876,3219),(884,3211),(888,3207),(903,3192),(907,3188),(909,3186),(910,3185),(915,3180),(917,3178),(918,3177),(921,3174),(922,3173),(924,3171),(931,3164),(933,3162),(934,3161),(937,3158),(938,3157),(940,3155),(946,3149),(948,3147),(952,3143),(963,3132),(965,3130),(966,3129),(969,3126),(970,3125),(977,3118),(978,3117),(980,3115),(984,3111),(993,3102),(994,3101),(996,3099),(1000,3095),(1008,3087)],[(127,3968),(191,3904),(223,3872),(239,3856),(247,3848),(251,3844),(253,3842),(319,3776),(351,3744),(367,3728),(375,3720),(379,3716),(381,3714),(415,3680),(431,3664),(439,3656),(443,3652),(445,3650),(463,3632),(471,3624),(475,3620),(477,3618),(487,3608),(491,3604),(493,3602),(499,3596),(501,3594),(505,3590),(575,3520),(607,3488),(623,3472),(631,3464),(635,3460),(637,3458),(671,3424),(687,3408),(695,3400),(699,3396),(701,3394),(719,3376),(727,3368),(731,3364),(733,3362),(743,3352),(747,3348),(749,3346),(755,3340),(757,3338),(761,3334),(799,3296),(815,3280),(823,3272),(827,3268),(829,3266),(847,3248),(855,3240),(859,3236),(861,3234),(871,3224),(875,3220),(877,3218),(885,3210),(889,3206),(911,3184),(919,3176),(923,3172),(925,3170),(935,3160),(939,3156),(941,3154),(947,3148),(949,3146),(953,3142),(967,3128),(971,3124),(973,3122),(979,3116),(981,3114),(985,3110),(995,3100),(997,3098),(1001,3094),(1009,3086),(1087,3008),(1119,2976),(1135,2960),(1143,2952),(1147,2948),(1149,2946),(1183,2912),(1199,2896),(1207,2888),(1211,2884),(1213,2882),(1231,2864),(1239,2856),(1243,2852),(1245,2850),(1255,2840),(1259,2836),(1261,2834),(1267,2828),(1269,2826),(1273,2822),(1311,2784),(1327,2768),(1335,2760),(1339,2756),(1341,2754),(1359,2736),(1367,2728),(1371,2724),(1373,2722),(1383,2712),(1387,2708),(1389,2706),(1397,2698),(1401,2694),(1423,2672),(1431,2664),(1435,2660),(1437,2658),(1447,2648),(1451,2644),(1453,2642),(1459,2636),(1461,2634),(1465,2630),(1479,2616),(1483,2612),(1485,2610),(1491,2604),(1493,2602),(1497,2598),(1507,2588),(1509,2586),(1513,2582),(1521,2574),(1567,2528),(1583,2512),(1591,2504),(1595,2500),(1597,2498),(1615,2480),(1623,2472),(1627,2468),(1629,2466),(1639,2456),(1643,2452),(1645,2450),(1653,2442),(1657,2438),(1679,2416),(1687,2408),(1691,2404),(1693,2402),(1703,2392),(1707,2388),(1709,2386),(1715,2380),(1717,2378),(1721,2374),(1735,2360),(1739,2356),(1747,2348),(1749,2346),(1753,2342),(1763,2332),(1765,2330),(1769,2326),(1777,2318),(1807,2288),(1815,2280),(1819,2276),(1821,2274),(1831,2264),(1835,2260),(1837,2258),(1863,2232),(1867,2228),(1869,2226),(1877,2218),(1881,2214),(1893,2202),(1897,2198),(1927,2168),(1931,2164),(1933,2162),(1939,2156),(1941,2154),(1945,2150),(1955,2140),(1957,2138),(1961,2134),(1987,2108),(1989,2106),(1993,2102),(2001,2094),(2017,2078)],[(255,3840),(383,3712),(447,3648),(479,3616),(495,3600),(503,3592),(507,3588),(639,3456),(703,3392),(735,3360),(751,3344),(759,3336),(763,3332),(831,3264),(863,3232),(879,3216),(887,3208),(891,3204),(927,3168),(943,3152),(951,3144),(955,3140),(975,3120),(983,3112),(987,3108),(999,3096),(1003,3092),(1011,3084),(1151,2944),(1215,2880),(1247,2848),(1263,2832),(1271,2824),(1275,2820),(1343,2752),(1375,2720),(1391,2704),(1399,2696),(1403,2692),(1439,2656),(1455,2640),(1463,2632),(1467,2628),(1487,2608),(1495,2600),(1499,2596),(1511,2584),(1515,2580),(1523,2572),(1599,2496),(1631,2464),(1647,2448),(1655,2440),(1659,2436),(1695,2400),(1711,2384),(1719,2376),(1723,2372),(1743,2352),(1751,2344),(1755,2340),(1767,2328),(1771,2324),(1779,2316),(1823,2272),(1839,2256),(1847,2248),(1851,2244),(1871,2224),(1879,2216),(1883,2212),(1895,2200),(1899,2196),(1935,2160),(1943,2152),(1947,2148),(1959,2136),(1963,2132),(1971,2124),(1991,2104),(1995,2100),(2003,2092),(2019,2076)],[(511,3584),(767,3328),(895,3200),(959,3136),(991,3104),(1007,3088),(1279,2816),(1407,2688),(1471,2624),(1503,2592),(1519,2576),(1663,2432),(1727,2368),(1759,2336),(1775,2320),(1855,2240),(1887,2208),(1903,2192),(1951,2144),(1967,2128),(1999,2096)],[(1023,3072),(1535,2560),(1791,2304),(1919,2176),(1983,2112),(2015,2080),(2559,1536),(2815,1280),(2943,1152),(3007,1088),(3039,1056),(3327,768),(3455,640),(3519,576),(3551,544),(3711,384),(3775,320),(3807,288),(3903,192),(3935,160),(3999,96)],[(2047,2048),(3071,1024),(3583,512),(3967,128),(4031,64)],[(4095,0)]]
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
  let θ':Fin 25→Fin 25→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 25) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 25) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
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
end SevenPatch25
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch70
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(1,(-1)),(1,0),(1,1),(2,(-1)),(2,0)}
def sites:Fin 24→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),(0,(-2),false),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true),(2,(-2),false),(2,(-2),true),(2,(-1),false),(2,(-1),true),(2,0,true)]
def lidx:Fin 12→Fin 24:=![2,4,7,9,11,13,15,17,18,20,22,23]
def ridx:Fin 12→Fin 24:=![0,1,3,5,6,8,10,12,14,16,19,21]
def lsite (i:Fin 12):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 12):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 12)):=[[0,1],[1,2],[0,3,4],[1,4,5],[2,5,6],[3,7],[4,7,8],[5,8,9],[6,9],[7,10],[8,10,11],[9,11]]
def E (i:Fin 12) (j:Fin 12):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 12) (j:Fin 12):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 12)):=[[0,1,3,4],[0,1,2,4,5],[1,2,5,6],[0,3,4,7],[0,1,3,4,5,7,8],[1,2,4,5,6,8,9],[2,5,6,9],[3,4,7,8,10],[4,5,7,8,9,10,11],[5,6,8,9,11],[7,8,10,11],[8,9,10,11]]
def opts (i:Fin 12):List (Fin 12):=go[i.val]?.getD []
def A (i j:Fin 12):Prop:=i≠j∧j∈opts i
instance (i j:Fin 12):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 12)):=[[0,0,0,2,2,0,0,0,0,0,0,0],[0,0,1,0,3,3,0,0,0,0,0,0],[0,1,0,0,0,4,4,0,0,0,0,0],[2,0,0,0,2,0,0,5,0,0,0,0],[2,3,0,2,0,3,0,6,6,0,0,0],[0,3,4,0,3,0,4,0,7,7,0,0],[0,0,4,0,0,4,0,0,0,8,0,0],[0,0,0,5,6,0,0,0,6,0,9,0],[0,0,0,0,6,7,0,6,0,7,10,10],[0,0,0,0,0,7,8,0,7,0,0,11],[0,0,0,0,0,0,0,9,10,0,0,10],[0,0,0,0,0,0,0,0,10,11,10,0]]
def via (i j:Fin 12):Fin 12:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 12):ℕ:=([2,3,2,2,3,3,2,3,3,3,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 24×Fin 24):=[(0,7),(1,9),(12,13),(14,15),(16,18),(19,20),(21,23)]
def pathList:List (List (Fin 24×Fin 24)) :=[[(11,3),(3,4),(4,1),(1,2),(2,0)],[(11,3),(3,4),(4,1)],[(11,3),(3,4),(4,1),(1,2)],[(11,3)],[(11,3),(3,4)],[(11,8),(8,9),(9,6),(6,7),(7,5)],[(11,8),(8,9),(9,6)],[(11,8),(8,9),(9,6),(6,7)],[(11,8)],[(11,8),(8,9)],[(11,10)],[],[(11,8),(8,9),(9,6),(6,15),(15,12)],[(11,8),(8,9),(9,6),(6,7),(7,5),(5,13)],[(11,8),(8,17),(17,14)],[(11,8),(8,9),(9,6),(6,15)],[(11,8),(8,17),(17,16)],[(11,8),(8,17)],[(11,10),(10,18)],[(11,8),(8,17),(17,14),(14,22),(22,19)],[(11,8),(8,9),(9,6),(6,15),(15,12),(12,20)],[(11,8),(8,17),(17,14),(14,22),(22,21)],[(11,8),(8,17),(17,14),(14,22)],[(11,8),(8,17),(17,16),(16,23)]]
def paths (i:Fin 24):List (Fin 24×Fin 24):=pathList[i.val]?.getD []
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
lemma deg_count:∀ i:Fin 12,(Finset.univ.filter (fun x:Fin 12=>E x i)).card=d i:=by decide +kernel
lemma deg_eq:degree E=fun i=>(d i:ℝ):=by funext i;unfold degree;rw [Finset.filter_congr_decidable _ _ _,deg_count]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(244515625,390625,244125000,2),(234375000,(-9765625),244140625,2),(9766250,16250,9750000,2),(375025,(-15625),390650,2),(16274,649,15625,2),(15624,(-25),15649,2)],[(244515625,390625,244125000,20),(234375000,(-9765625),244140625,20),(9766250,16250,9750000,20),(375025,(-15625),390650,20),(16274,649,15625,20),(15624,(-25),15649,20)],[(244515626,390626,244125000,2),(244515625,390625,244125000,72),(244515601,390601,244125000,2),(244515000,390625,244124375,2),(244125001,(-15649),244140650,2),(244124351,(-16250),244140601,2),(234765650,(-9765625),244531275,2),(234765000,(-9375000),244140000,2),(234375025,(-9765625),244140650,2),(234375000,(-9765625),244140625,72),(234374976,(-9765649),244140625,2),(234374351,(-9765649),244140000,2),(9766250,16250,9750000,72),(9766249,16225,9750024,2),(9766225,16250,9749975,2),(9765624,15649,9749975,2),(9375625,(-390000),9765625,2),(9374975,(-390650),9765625,2),(375025,(-15625),390650,72),(374400,(-16250),390650,2),(374376,(-16250),390626,2),(374351,(-16250),390601,2),(16274,649,15625,72),(15624,(-25),15649,72)],[(244515626,390601,244125025,12),(244515625,(-15625),244531250,112),(244515601,(-15649),244531250,10),(244515000,(-16250),244531250,10),(244125001,(-15600),244140601,10),(244124351,(-15649),244140000,10),(234765650,(-15600),234781250,12),(234765000,(-16250),234781250,12),(234375025,(-15600),234390625,10),(234375000,(-15625),234390625,112),(234374976,(-15649),234390625,10),(234374351,(-15649),234390000,12),(9766250,15625,9750625,112),(9766249,15600,9750649,12),(9766225,15600,9750625,10),(9765624,15600,9750024,10),(9375625,16250,9359375,10),(9374975,15600,9359375,10),(375025,(-15625),390650,112),(374400,(-15600),390000,10),(374376,(-16225),390601,12),(374351,(-15649),390000,10),(16274,649,15625,112),(15624,(-1),15625,112)],[(244515626,(-15649),244531275,22),(244515625,390625,244125000,36),(244515625,375000,244140625,34),(244515601,390601,244125000,14),(244515000,10140625,234374375,11),(244515000,390000,244125000,3),(244125001,(-16249),244141250,14),(244124351,(-625),244124976,14),(234765650,25,234765625,22),(234765000,375000,234390000,22),(234375025,(-9749975),244125000,14),(234375000,(-9765625),244140625,70),(234374976,(-9750024),244125000,11),(234374976,(-390649),234765625,3),(234374351,(-9766274),244140625,22),(9766250,15625,9750625,70),(9766249,16249,9750000,11),(9766249,15600,9750649,11),(9766225,(-234374375),244140600,14),(9765624,(-650),9766274,3),(9765624,(-25),9765649,11),(9375625,(-390000),9765625,14),(9374975,(-25),9375000,14),(375025,25,375000,70),(374400,25,374375,14),(374376,(-16225),390601,11),(374376,(-625),375001,11),(374351,(-650),375001,14),(16274,625,15649,70),(15624,(-1),15625,70)],[(244515626,390626,244125000,12),(244515625,390625,244125000,12),(244515601,(-15649),244531250,6),(244515000,9749999,234765001,6),(244125001,(-15625),244140626,6),(244124351,9749976,234374375,6),(234765650,(-15600),234781250,12),(234765000,375000,234390000,12),(234375025,(-10140625),244515650,6),(234375000,(-15625),234390625,12),(234374976,(-390649),234765625,6),(234374351,(-9750649),244125000,4),(234374351,(-15649),234390000,8),(9766250,625,9765625,12),(9766249,15600,9750649,2),(9766249,624,9765625,10),(9766225,(-234765001),244531226,3),(9766225,16250,9749975,3),(9765624,(-1),9765625,6),(9375625,625,9375000,6),(9374975,(-375001),9749976,6),(375025,(-15600),390625,12),(374400,(-600),375000,6),(374376,(-16250),390626,8),(374376,(-624),375000,4),(374351,(-625),374976,6),(16274,24,16250,12),(15624,(-25),15649,12)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 13):∀ a∈as k.val,SevenLoss.splitOK 12 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 90792 13 [(244531900,2570362777375476097577609919730514358879432088174773609453125000),(244531899,2570362777375476097577609919730514358879432088174773609453125000),(244531875,2570419398050447329556431434167242873714975272803059238418750000),(244531275,5140952037762650736371340100592112376619250619426308030804375000),(244531274,2570419398050447329556431434167242873714975272803059238418750000),(244531251,2570405242667333816139485433751824464570692591454977320984375000),(244531250,7711697011651537070571380973800249168160321859891602474712700000),(244531226,2570419398050447329556431434167242873714975272803059238418750000),(244530650,2570362777375476097577609919730514358879432088174773609453125000),(244530626,2570348622304174480293801819932513794329528023808092396289062500),(244530625,2570419398050447329556431434167242873714975272803059238418750000),(244530601,2570362777375476097577609919730514358879432088174773609453125000),(244515650,2570490174186486658830346466413449964660184536541804448623125000),(244515626,(-84930817574466546437714032729643935351313361648055293750000)),(244515625,(-84932688454429193203181926491627056200186977741733354500000)),(244515601,(-42465525716747984562200011419538244090810081444343762500000)),(244515025,2570376932524730581571869234155823335470884462721614894656250000),(244515001,2570391087596032198855677333953823900020788527088296107820312500),(244515000,(-42465525716747984562200011419538244090810081444343762500000)),(244514976,14155149254483994259314425308976591452374546841285203125000),(244141275,2570376932524730581571869234155823335470884462721614894656250000),(244141274,2570419398050447329556431434167242873714975272803059238418750000),(244141250,5140980349308415874740348396101656623734247008173282870730750000),(244141249,2570362777375476097577609919730514358879432088174773609453125000),(244141225,2570376932524730581571869234155823335470884462721614894656250000),(244140650,5140980349308415874740348396101656623734247008173282870730750000),(244140649,2570476019972674731915742615262897682482610097084637136904500000),(244140626,2570419398050447329556431434167242873714975272803059238418750000),(244140625,12853328524875722519044825809945022631973773883150472941780084500),(244140624,2570419398050447329556431434167242873714975272803059238418750000),(244140601,2570476019972674731915742615262897682482610097084637136904500000),(244140600,5140980349308415874740348396101656623734247008173282870730750000),(244140025,2570376932524730581571869234155823335470884462721614894656250000),(244140001,2570362777375476097577609919730514358879432088174773609453125000),(244140000,5140980349308415874740348396101656623734247008173282870730750000),(244139976,2570419398050447329556431434167242873714975272803059238418750000),(244139975,2570376932524730581571869234155823335470884462721614894656250000),(244125025,2570490174186486658830346466413449964660184536541804448623125000),(244125001,(-42465525716747984562200011419538244090810081444343762500000)),(244125000,2570730816946699602756921846860622838163411305919265283775262500),(244124976,127396811010561252736546682935605780752448367030839170000000),(244124400,2570376932524730581571869234155823335470884462721614894656250000),(244124376,2570376932524730581571869234155823335470884462721614894656250000),(244124375,2570490174186486658830346466413449964660184536541804448623125000),(244124351,(-42465525716747984562200011419538244090810081444343762500000)),(234781275,2570405242667333816139485433751824464570692591454977320984375000),(234781274,2570362777375476097577609919730514358879432088174773609453125000),(234781251,2570348622304174480293801819932513794329528023808092396289062500),(234781250,5140952037762650736371340100592112376619250619426308030804375000),(234781226,2570362777375476097577609919730514358879432088174773609453125000),(234780650,2570348622304174480293801819932513794329528023808092396289062500),(234780626,2570334467310825300431476013968287848971436929075988555175781250),(234780625,2570405242667333816139485433751824464570692591454977320984375000),(234780601,2570348622304174480293801819932513794329528023808092396289062500),(234765650,(-84930817574466546437714032729643935351313361648055293750000)),(234765626,2570391087596032198855677333953823900020788527088296107820312500),(234765625,2570490174186486658830346466413449964660184536541804448623125000),(234765601,2570376932524730581571869234155823335470884462721614894656250000),(234765025,2570391087596032198855677333953823900020788527088296107820312500),(234765001,5140796330029508273441746965410790714166306869093958612664062500),(234765000,(-84930817574466546437714032729643935351313361648055293750000)),(234764976,2570391087596032198855677333953823900020788527088296107820312500),(234749376,2570334467310825300431476013968287848971436929075988555175781250),(234390650,2570419398050447329556431434167242873714975272803059238418750000),(234390649,2570419398050447329556431434167242873714975272803059238418750000),(234390626,2570362777375476097577609919730514358879432088174773609453125000),(234390625,7711697011651537070571380973800249168160321859891602474712700000),(234390624,2570362777375476097577609919730514358879432088174773609453125000),(234390601,2570419398050447329556431434167242873714975272803059238418750000),(234390600,2570419398050447329556431434167242873714975272803059238418750000),(234390025,2570362777375476097577609919730514358879432088174773609453125000),(234390001,2570348622304174480293801819932513794329528023808092396289062500),(234390000,5140952037762650736371340100592112376619250619426308030804375000),(234389976,2570405242667333816139485433751824464570692591454977320984375000),(234389975,2570362777375476097577609919730514358879432088174773609453125000),(234375025,(-42465525716747984562200011419538244090810081444343762500000)),(234375001,14155149254483994259314425308976591452374546841285203125000),(234375000,(-84932688454429193203181926491627056200186977741733354500000)),(234374976,(-42465525716747984562200011419538244090810081444343762500000)),(234374400,2570376932524730581571869234155823335470884462721614894656250000),(234374376,2570391087596032198855677333953823900020788527088296107820312500),(234374375,2570490174186486658830346466413449964660184536541804448623125000),(234374351,(-84930817574466546437714032729643935351313361648055293750000)),(10141275,2570362777375476097577609919730514358879432088174773609453125000),(10141274,2570362777375476097577609919730514358879432088174773609453125000),(10141250,2570419398050447329556431434167242873714975272803059238418750000),(10140650,2570419398050447329556431434167242873714975272803059238418750000),(10140649,2570376932524730581571869234155823335470884462721614894656250000),(10140626,2570362777375476097577609919730514358879432088174773609453125000),(10140625,5140980349308415874740348396101656623734247008173282870730750000),(10140601,2570376932524730581571869234155823335470884462721614894656250000),(9766274,2570490174186486658830346466413449964660184536541804448623125000),(9766250,(-84932688454429193203181926491627056200186977741733354500000)),(9766249,(-84930817574466546437714032729643935351313361648055293750000)),(9766225,(-42465525716747984562200011419538244090810081444343762500000)),(9765649,2570490174186486658830346466413449964660184536541804448623125000),(9765625,2570730816946699602756921846860622838163411305919265283775262500),(9765624,(-42465525716747984562200011419538244090810081444343762500000)),(9765600,127396811010561252736546682935605780752448367030839170000000),(9750650,2570419398050447329556431434167242873714975272803059238418750000),(9750649,5140952037762650736371340100592112376619250619426308030804375000),(9750625,7711697011651537070571380973800249168160321859891602474712700000),(9750624,2570405242667333816139485433751824464570692591454977320984375000),(9750600,2570419398050447329556431434167242873714975272803059238418750000),(9750025,2570476019972674731915742615262897682482610097084637136904500000),(9750024,5140980349308415874740348396101656623734247008173282870730750000),(9750001,2570419398050447329556431434167242873714975272803059238418750000),(9750000,12853328524875722519044825809945022631973773883150472941780084500),(9749999,2570419398050447329556431434167242873714975272803059238418750000),(9749976,5140980349308415874740348396101656623734247008173282870730750000),(9749975,2570476019972674731915742615262897682482610097084637136904500000),(9375649,2570376932524730581571869234155823335470884462721614894656250000),(9375625,(-42465525716747984562200011419538244090810081444343762500000)),(9375624,2570391087596032198855677333953823900020788527088296107820312500),(9375600,14155149254483994259314425308976591452374546841285203125000),(9375024,2570376932524730581571869234155823335470884462721614894656250000),(9375000,2570490174186486658830346466413449964660184536541804448623125000),(9374999,2570376932524730581571869234155823335470884462721614894656250000),(9374975,(-42465525716747984562200011419538244090810081444343762500000)),(9360024,2570362777375476097577609919730514358879432088174773609453125000),(9360000,2570419398050447329556431434167242873714975272803059238418750000),(9359999,2570348622304174480293801819932513794329528023808092396289062500),(9359975,2570362777375476097577609919730514358879432088174773609453125000),(9359399,2570376932524730581571869234155823335470884462721614894656250000),(9359375,5140980349308415874740348396101656623734247008173282870730750000),(9359374,2570362777375476097577609919730514358879432088174773609453125000),(9359351,2570376932524730581571869234155823335470884462721614894656250000),(9359350,2570419398050447329556431434167242873714975272803059238418750000),(391275,2570419398050447329556431434167242873714975272803059238418750000),(391274,2570419398050447329556431434167242873714975272803059238418750000),(391250,2570476019972674731915742615262897682482610097084637136904500000),(390650,7711697011651537070571380973800249168160321859891602474712700000),(390649,5140980349308415874740348396101656623734247008173282870730750000),(390626,5140952037762650736371340100592112376619250619426308030804375000),(390625,12853328524875722519044825809945022631973773883150472941780084500),(390601,5140980349308415874740348396101656623734247008173282870730750000),(390025,2570419398050447329556431434167242873714975272803059238418750000),(390001,2570405242667333816139485433751824464570692591454977320984375000),(390000,2570476019972674731915742615262897682482610097084637136904500000),(389976,2570419398050447329556431434167242873714975272803059238418750000),(375025,(-84932688454429193203181926491627056200186977741733354500000)),(375001,2570490174186486658830346466413449964660184536541804448623125000),(375000,2570730816946699602756921846860622838163411305919265283775262500),(374976,2570490174186486658830346466413449964660184536541804448623125000),(374400,(-42465525716747984562200011419538244090810081444343762500000)),(374376,(-84930817574466546437714032729643935351313361648055293750000)),(374375,127396811010561252736546682935605780752448367030839170000000),(374351,(-42465525716747984562200011419538244090810081444343762500000)),(16274,(-84932688454429193203181926491627056200186977741733354500000)),(16250,2570730816946699602756921846860622838163411305919265283775262500),(16249,2570490174186486658830346466413449964660184536541804448623125000),(16225,2570490174186486658830346466413449964660184536541804448623125000),(15649,2570730816946699602756921846860622838163411305919265283775262500),(15625,5141815531177845376035586139783371082852739840435750360177694500),(15624,(-84932688454429193203181926491627056200186977741733354500000)),(15600,2570730816946699602756921846860622838163411305919265283775262500),(650,5140980349308415874740348396101656623734247008173282870730750000),(649,7711697011651537070571380973800249168160321859891602474712700000),(625,12853328524875722519044825809945022631973773883150472941780084500),(624,5140952037762650736371340100592112376619250619426308030804375000),(600,5140980349308415874740348396101656623734247008173282870730750000),(25,12853328524875722519044825809945022631973773883150472941780084500),(24,12853328524875722519044825809945022631973773883150472941780084500),(1,7711697011651537070571380973800249168160321859891602474712700000),(0,25709120222835164057037918247507303132142872188433204685669312876)]
def codeData:List (List ℤ):=[[0,0,0,(-1),(-1),0,0,0,0,0,0,0],[0,0,0,0,(-25),(-25),0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,625,0,0,0,0],[1,25,0,0,0,0,0,0,15625,0,0,0],[0,25,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,390625,0,0],[0,0,0,(-625),0,0,0,0,15625,0,9765625,0],[0,0,0,0,(-15625),0,0,(-15625),0,0,0,0],[0,0,0,0,0,0,(-390625),0,0,0,0,244140625],[0,0,0,0,0,0,0,(-9765625),0,0,0,0],[0,0,0,0,0,0,0,0,0,(-244140625),0,0]]
def code (i j:Fin 12):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 12)×ℕ):=[((0,[0,1,3,4]),4095),((1,[0,1,2,4,5]),4095),((2,[1,2,5,6]),4095),((3,[0,3,4,7]),4095),((4,[0,1,3,4,5,7,8]),4095),((5,[1,2,4,5,6,8,9]),4094),((6,[2,5,6,9]),4092),((7,[3,4,7,8,10]),4088),((8,[4,5,7,8,9,10,11]),4080),((9,[5,6,8,9,11]),4064),((10,[7,8,10,11]),3968),((11,[8,9,10,11]),3840)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,4095)],[(1,4094),(2,4093),(8,4087),(16,4079)],[(3,4092),(5,4090),(6,4089),(9,4086),(10,4085),(12,4083),(17,4078),(18,4077),(20,4075),(24,4071),(33,4062),(34,4061),(40,4055),(48,4047)],[(7,4088),(11,4084),(13,4082),(14,4081),(19,4076),(21,4074),(22,4073),(26,4069),(28,4067),(35,4060),(37,4058),(38,4057),(41,4054),(42,4053),(44,4051),(49,4046),(50,4045),(52,4043),(56,4039),(67,4028),(69,4026),(70,4025),(73,4022),(74,4021),(76,4019),(81,4014),(82,4013),(84,4011),(88,4007),(97,3998),(98,3997),(104,3991),(112,3983)],[(15,4080),(23,4072),(27,4068),(29,4066),(30,4065),(39,4056),(43,4052),(45,4050),(46,4049),(51,4044),(53,4042),(54,4041),(57,4038),(58,4037),(60,4035),(71,4024),(75,4020),(77,4018),(78,4017),(83,4012),(85,4010),(86,4009),(89,4006),(90,4005),(92,4003),(99,3996),(105,3990),(106,3989),(113,3982),(114,3981),(120,3975),(135,3960),(139,3956),(141,3954),(142,3953),(147,3948),(149,3946),(150,3945),(154,3941),(156,3939),(163,3932),(165,3930),(166,3929),(169,3926),(170,3925),(172,3923),(177,3918),(178,3917),(180,3915),(184,3911),(195,3900),(197,3898),(198,3897),(201,3894),(202,3893),(204,3891),(209,3886),(210,3885),(212,3883),(216,3879),(225,3870),(226,3869),(232,3863),(240,3855)],[(31,4064),(47,4048),(55,4040),(59,4036),(61,4034),(62,4033),(79,4016),(87,4008),(91,4004),(93,4002),(94,4001),(103,3992),(107,3988),(109,3986),(110,3985),(115,3980),(117,3978),(118,3977),(121,3974),(122,3973),(124,3971),(143,3952),(151,3944),(155,3940),(157,3938),(158,3937),(167,3928),(171,3924),(173,3922),(174,3921),(179,3916),(181,3914),(182,3913),(185,3910),(186,3909),(188,3907),(199,3896),(203,3892),(205,3890),(206,3889),(211,3884),(213,3882),(214,3881),(217,3878),(218,3877),(220,3875),(227,3868),(229,3866),(230,3865),(233,3862),(234,3861),(236,3859),(241,3854),(242,3853),(244,3851),(248,3847),(271,3824),(279,3816),(283,3812),(285,3810),(286,3809),(295,3800),(299,3796),(301,3794),(302,3793),(307,3788),(309,3786),(310,3785),(313,3782),(314,3781),(316,3779),(327,3768),(331,3764),(333,3762),(334,3761),(339,3756),(341,3754),(342,3753),(345,3750),(346,3749),(348,3747),(355,3740),(361,3734),(362,3733),(369,3726),(370,3725),(376,3719),(391,3704),(395,3700),(397,3698),(398,3697),(403,3692),(405,3690),(406,3689),(410,3685),(412,3683),(419,3676),(421,3674),(422,3673),(425,3670),(426,3669),(428,3667),(433,3662),(434,3661),(436,3659),(440,3655),(451,3644),(453,3642),(454,3641),(457,3638),(458,3637),(460,3635),(465,3630),(466,3629),(468,3627),(472,3623),(481,3614),(482,3613),(488,3607),(496,3599)],[(63,4032),(95,4000),(111,3984),(119,3976),(123,3972),(125,3970),(159,3936),(175,3920),(183,3912),(187,3908),(189,3906),(207,3888),(215,3880),(219,3876),(221,3874),(231,3864),(235,3860),(237,3858),(243,3852),(245,3850),(249,3846),(287,3808),(303,3792),(311,3784),(315,3780),(317,3778),(335,3760),(343,3752),(347,3748),(349,3746),(359,3736),(363,3732),(365,3730),(371,3724),(373,3722),(377,3718),(399,3696),(407,3688),(411,3684),(413,3682),(423,3672),(427,3668),(429,3666),(435,3660),(437,3658),(441,3654),(455,3640),(459,3636),(461,3634),(467,3628),(469,3626),(473,3622),(483,3612),(485,3610),(489,3606),(497,3598),(543,3552),(559,3536),(567,3528),(571,3524),(573,3522),(591,3504),(599,3496),(603,3492),(605,3490),(615,3480),(619,3476),(621,3474),(627,3468),(629,3466),(633,3462),(655,3440),(663,3432),(667,3428),(669,3426),(679,3416),(683,3412),(685,3410),(691,3404),(693,3402),(697,3398),(711,3384),(715,3380),(717,3378),(723,3372),(725,3370),(729,3366),(739,3356),(741,3354),(745,3350),(753,3342),(783,3312),(791,3304),(795,3300),(797,3298),(807,3288),(811,3284),(813,3282),(819,3276),(821,3274),(825,3270),(839,3256),(843,3252),(845,3250),(851,3244),(853,3242),(857,3238),(867,3228),(873,3222),(881,3214),(903,3192),(907,3188),(909,3186),(915,3180),(917,3178),(931,3164),(933,3162),(937,3158),(945,3150),(963,3132),(965,3130),(969,3126),(977,3118),(993,3102)],[(127,3968),(191,3904),(223,3872),(239,3856),(247,3848),(251,3844),(319,3776),(351,3744),(367,3728),(375,3720),(379,3716),(415,3680),(431,3664),(439,3656),(443,3652),(463,3632),(471,3624),(475,3620),(487,3608),(491,3604),(499,3596),(575,3520),(607,3488),(623,3472),(631,3464),(635,3460),(671,3424),(687,3408),(695,3400),(699,3396),(719,3376),(727,3368),(731,3364),(743,3352),(747,3348),(755,3340),(799,3296),(815,3280),(823,3272),(827,3268),(847,3248),(855,3240),(859,3236),(871,3224),(875,3220),(883,3212),(911,3184),(919,3176),(923,3172),(935,3160),(939,3156),(947,3148),(967,3128),(971,3124),(979,3116),(995,3100)],[(255,3840),(383,3712),(447,3648),(479,3616),(495,3600),(503,3592),(639,3456),(703,3392),(735,3360),(751,3344),(759,3336),(831,3264),(863,3232),(879,3216),(887,3208),(927,3168),(943,3152),(951,3144),(975,3120),(983,3112),(999,3096),(1151,2944),(1215,2880),(1247,2848),(1263,2832),(1271,2824),(1343,2752),(1375,2720),(1391,2704),(1399,2696),(1439,2656),(1455,2640),(1463,2632),(1487,2608),(1495,2600),(1511,2584),(1599,2496),(1631,2464),(1647,2448),(1655,2440),(1695,2400),(1711,2384),(1719,2376),(1743,2352),(1751,2344),(1767,2328),(1823,2272),(1839,2256),(1847,2248),(1871,2224),(1879,2216),(1895,2200),(1935,2160),(1943,2152),(1959,2136),(1991,2104)],[(511,3584),(767,3328),(895,3200),(959,3136),(991,3104),(1007,3088),(1279,2816),(1407,2688),(1471,2624),(1503,2592),(1519,2576),(1663,2432),(1727,2368),(1759,2336),(1775,2320),(1855,2240),(1887,2208),(1903,2192),(1951,2144),(1967,2128),(1999,2096),(2303,1792),(2431,1664),(2495,1600),(2527,1568),(2543,1552),(2687,1408),(2751,1344),(2783,1312),(2799,1296),(2879,1216),(2911,1184),(2927,1168),(2975,1120),(2991,1104),(3023,1072),(3199,896),(3263,832),(3295,800),(3311,784),(3391,704),(3423,672),(3439,656),(3487,608),(3503,592),(3535,560),(3647,448),(3679,416),(3695,400),(3743,352),(3759,336),(3791,304),(3871,224),(3887,208),(3919,176),(3983,112)],[(1023,3072),(1535,2560),(1791,2304),(1919,2176),(1983,2112),(2015,2080),(2559,1536),(2815,1280),(2943,1152),(3007,1088),(3039,1056),(3327,768),(3455,640),(3519,576),(3551,544),(3711,384),(3775,320),(3807,288),(3903,192),(3935,160),(3999,96)],[(2047,2048),(3071,1024),(3583,512),(3839,256),(3967,128)],[(4095,0)]]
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
  let θ':Fin 24→Fin 24→ℝ:=fun i j=>θg (sites i) (sites j)
  have hs':∀ i j,θ' j i= -θ' i j:=fun i j=>hsg _ _
  have hz (u v:Fin 24) (h:treeEdge paths u v):θ' u v=0:=by
    change ambientGauge sites paths θ (sites u) (sites v)=0
    rw [ambient_gauge_sites sites hsiteInj paths θ]
    exact gauge_tree_zero _ (fun i j=>hs _ _) paths u v h
  have conv (u v:Fin 24) (h:(u,v)∈es∨(v,u)∈es∨treeEdge paths u v):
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
end SevenPatch70
end

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy HuckelPureIso74
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro H hb h7 hc _ _ hp θ hs _
  obtain ⟨j,e,_,he⟩ := SevenCell.exhaust H hb h7 hp
  have hn : (verts (SevenCell.S7 j)).card ≤ 25 := by
    rw [← SevenCell.verts_card e, he]
    exact hc
  have hz : ZeroFlux (SevenCell.S7 j) := by
    rcases SevenCell.small j hn with rfl | rfl | rfl | rfl
    · exact SevenPatch11.energy
    · exact SevenPatch24.energy
    · exact SevenPatch25.energy
    · exact SevenPatch70.energy
  rw [← he]
  exact zeroFlux_map e _ hz θ hs
