import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3: hypothesis H3 of reduction benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1
-- Credit: @bigdog69-lab
-- H3 := ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → H.card = 7 → (verts H).card = 26 → (H.filter (fun c => (H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))).card = 4)).card < 2 →     (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →     (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧       (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧       ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →     (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧       2 ≤ (cellsOf u ∩ cellsOf v).card) →     ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,       (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →       traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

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
theorem few : ∀ j, (verts (S7 j)).card = 26 → four (S7 j) < 2 →
    j=34 ∨ j=59 ∨ j=60 ∨ j=61 ∨ j=64 := by decide +kernel

end SevenCell
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/391768
-- Adapted block and gauge arguments, with new seven-cell certificates.
noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch34
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(0,2),(1,(-1)),(1,0),(2,(-1)),(2,0)}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),((-1),2,false),((-1),2,true),(0,(-2),false),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(2,(-2),false),(2,(-2),true),(2,(-1),false),(2,(-1),true),(2,0,true)]
def lidx:Fin 13→Fin 26:=![2,4,6,9,11,13,14,16,18,20,22,24,25]
def ridx:Fin 13→Fin 26:=![12,5,3,10,1,0,8,7,15,17,21,23,19]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[4,5],[2,4],[1,2],[5,6,7],[3,4,6],[0,2,3],[0,1],[7,8],[6,8,9],[3,9,12],[8,10],[9,10,11],[11,12]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2,3],[0,1,2],[0,1,2,3,4],[0,2,3,4,6,9,12],[2,3,4,5,6],[4,5,6,7],[3,4,5,6,7,8,9],[5,6,7,8],[6,7,8,9,10],[3,6,8,9,10,11,12],[8,9,10,11],[9,10,11,12],[3,9,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,6,5,5,0,0,0,0,0,0,0,0,0],[6,0,2,0,0,0,0,0,0,0,0,0,0],[5,2,0,5,1,0,0,0,0,0,0,0,0],[5,0,5,0,4,0,4,0,0,9,0,0,9],[0,0,1,4,0,0,4,0,0,0,0,0,0],[0,0,0,0,0,0,3,3,0,0,0,0,0],[0,0,0,4,4,3,0,3,8,8,0,0,0],[0,0,0,0,0,3,3,0,7,0,0,0,0],[0,0,0,0,0,0,8,7,0,8,10,0,0],[0,0,0,9,0,0,8,0,8,0,11,11,9],[0,0,0,0,0,0,0,0,10,11,0,11,0],[0,0,0,0,0,0,0,0,0,11,11,0,12],[0,0,0,9,0,0,0,0,0,9,0,12,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([2,2,3,3,3,2,3,2,3,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,9),(1,11),(5,6),(15,16),(17,18),(21,22),(23,25)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,13),(13,3),(3,4),(4,1),(1,2),(2,0)],[(12,13),(13,3),(3,4),(4,1)],[(12,13),(13,3),(3,4),(4,1),(1,2)],[(12,13),(13,3)],[(12,13),(13,3),(3,4)],[(12,14),(14,5)],[(12,13),(13,3),(3,6)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7)],[(12,13),(13,10),(10,11),(11,8)],[(12,13),(13,10),(10,11),(11,8),(8,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,14)],[(12,13),(13,10),(10,11),(11,8),(8,18),(18,15)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,7),(7,16)],[(12,13),(13,10),(10,20),(20,17)],[(12,13),(13,10),(10,11),(11,8),(8,18)],[(12,13),(13,10),(10,20),(20,19)],[(12,13),(13,10),(10,20)],[(12,13),(13,10),(10,20),(20,17),(17,24),(24,21)],[(12,13),(13,10),(10,11),(11,8),(8,18),(18,15),(15,22)],[(12,13),(13,10),(10,20),(20,17),(17,24),(24,23)],[(12,13),(13,10),(10,20),(20,17),(17,24)],[(12,13),(13,10),(10,20),(20,19),(19,25)]]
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
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(373071582,(-14348907),387420489,2),(14368590,551124,13817466,2),(551150,19709,531441,2),(531440,(-27),531467,2)],[(373071582,(-14348907),387420489,26),(14368590,551124,13817466,24),(551150,19709,531441,24),(531440,(-27),531467,22)],[(386889049,(-531467),387420516,2),(386869339,13817440,373051899,2),(373071609,(-14348907),387420516,2),(373071582,(-14348907),387420489,128),(373071556,(-14368616),387440172,2),(373051873,(-14368616),387420489,2),(14368590,551124,13817466,108),(14368589,551097,13817492,2),(14368563,(-373051899),387420462,2),(14348906,531467,13817439,2),(551150,19709,531441,108),(531440,(-27),531467,92),(530711,(-756),531467,2)],[(386889049,(-531414),387420463,14),(386869339,(-19709),386889048,16),(373072311,(-13816737),386889048,2),(373071609,(-13817439),386889048,14),(373071582,(-13817466),386889048,298),(373071556,(-13817492),386889048,16),(373070853,(-13818195),386889048,2),(373051873,(-13837175),386889048,18),(14369319,532170,13837149,2),(14368590,531441,13837149,228),(14368589,531414,13837175,14),(14368563,531414,13837149,12),(14367861,530712,13837149,2),(14348906,531414,13817492,12),(551879,19709,532170,2),(551150,19709,531441,226),(550421,19709,530712,2),(531440,26,531414,182),(530711,(-703),531414,16)],[(386889778,(-530712),387420490,2),(386889049,1,386889048,32),(386869339,(-19709),386889048,40),(373072338,(-530712),373603050,2),(373072311,(-13816737),386889048,12),(373071609,(-13817439),386889048,32),(373071582,(-13817466),386889048,332),(373071556,(-13817492),386889048,40),(373070853,(-13818195),386889048,12),(373051873,(-13837175),386889048,54),(14369319,532170,13837149,10),(14368590,531441,13837149,226),(14368589,531414,13837175,34),(14368563,551124,13817439,24),(14367861,530712,13837149,10),(14367860,530685,13837175,2),(14367834,530685,13837149,2),(14348906,531467,13817439,24),(14348177,530685,13817492,2),(551879,19709,532170,10),(551150,19709,531441,220),(550421,19709,530712,10),(531440,(-1),531441,172),(530711,(-1),530712,42)],[(386889778,(-531467),387421245,8),(386889049,(-531467),387420516,26),(386870068,13817440,373052628,2),(386869339,(-551124),387420463,8),(386869339,(-19683),386889022,28),(386868610,(-531467),387400077,2),(373072338,20412,373051926,8),(373072311,(-14348178),387420489,20),(373072285,(-530712),373602997,2),(373071609,(-13817439),386889048,26),(373071582,(-13817466),386889048,156),(373071556,(-531467),373603023,36),(373070853,(-13817466),386888319,20),(373070827,(-13817466),386888293,2),(373052602,(-13817492),386870094,2),(373051873,(-531467),373583340,9),(373051873,(-26),373051899,53),(373051144,(-532170),373583314,2),(14369319,551853,13817466,14),(14368590,551124,13817466,88),(14368589,551097,13817492,32),(14368563,530685,13837878,18),(14367861,(-373051899),387419760,14),(14367860,530738,13837122,8),(14367834,550368,13817466,2),(14367834,19656,14348178,4),(14348906,(-1),14348907,18),(14348177,(-20439),14368616,6),(551879,756,551123,12),(551150,26,551124,86),(550421,(-13818195),14368616,12),(531440,(-730),532170,70),(530711,(-386889022),387419733,31),(530711,(-703),531414,9)],[(386889778,1,386889777,6),(386889049,(-550394),387439443,6),(386870068,13818169,373051899,2),(386869339,13817440,373051899,10),(386868610,(-756),386869366,2),(373072338,(-13817439),386889777,6),(373072311,(-14348907),387421218,6),(373072311,(-13816737),386889048,2),(373072285,(-14348204),387420489,2),(373071609,(-530685),373602294,6),(373071582,(-13817466),386889048,22),(373071556,(-14348933),387420489,10),(373070853,(-532170),373603023,8),(373070827,(-14349662),387420489,2),(373052602,(-13836420),386889022,4),(373051873,(-531467),373583340,20),(373051144,(-531467),373582611,4),(14369319,551853,13817466,4),(14368590,19683,14348907,8),(14368589,19682,14348907,8),(14368563,(-373051900),387420463,4),(14367861,(-373052628),387420489,4),(14367860,551123,13816737,8),(14367834,551097,13816737,4),(14348906,532196,13816710,4),(14348177,(-1),14348178,4),(551879,(-13816737),14368616,2),(551150,(-386889048),387440198,10),(550421,(-386870095),387420516,1),(550421,18954,531467,1),(531440,(-730),532170,10),(530711,(-703),531414,10)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 216978 14 [(387440928,38711417469000885564693851581241014105109072901485732963459993518396401704),(387440927,89205447229918299846284321480975149911072207221633736360339004047388),(387440901,38711774291817620071419285303111326438178287733539497448353428608334733488),(387440199,38711685086164827281153049952946261141353705784007858401782078313274351016),(387440198,38712309527173320232641235221790352166553524272475871878681761905083327108),(387440172,116137553032395516978494698088029757398104470184189505660905981095357650540),(387440171,38711595880100908273259933215727560377083565923224593643767704152460831564),(387440145,38711685086164827281153049952946261141353705784007858401782078313274351016),(387439469,89205447229918299846284321480975149911072207221633736360339004047388),(387439443,38711774291817620071419285303111326438178287733539497448353428608334733488),(387439442,38711328263553655646394005296919533129959161829278511329723633179392354316),(387439416,38711417469000885564693851581241014105109072901485732963459993518396401704),(387421245,77424262230090963012626602159388224876706305027754230007342901147482490456),(387421244,89206269481879859505803062285085944810738107682170849364116869854536),(387421219,38711685085548138191559779500049041352233476995431815277504064491464878952),(387421218,77425778743866914700898951781354423664756890560514651970349599250993029014),(387421192,89206269481879859505803062285085944810738107682170849364116869854536),(387420516,77424797474285905985068430595856552999601338487727271794046912681111185624),(387420515,38712666358212608460993277008552747105022307236990260595672861410092288376),(387420490,38711952704562148597882190565763624155158980317746524806623316771201330408),(387420489,270996603963526818806767884391084298036582243336503304302948477109198638662),(387420488,38711952704562148597882190565763624155158980317746524806623316771201330408),(387420463,38712666358212608460993277008552747105022307236990260595672861410092288376),(387420462,77424797474285905985068430595856552999601338487727271794046912681111185624),(387419786,89206269481879859505803062285085944810738107682170849364116869854536),(387419760,77425778743866914700898951781354423664756890560514651970349599250993029014),(387419759,38711685085548138191559779500049041352233476995431815277504064491464878952),(387419734,89206269481879859505803062285085944810738107682170849364116869854536),(387419733,77424262230090963012626602159388224876706305027754230007342901147482490456),(387401562,38711417469000885564693851581241014105109072901485732963459993518396401704),(387401536,38711328263553655646394005296919533129959161829278511329723633179392354316),(387401535,38711774291817620071419285303111326438178287733539497448353428608334733488),(387401509,89205447229918299846284321480975149911072207221633736360339004047388),(387400833,38711685086164827281153049952946261141353705784007858401782078313274351016),(387400807,38711595880100908273259933215727560377083565923224593643767704152460831564),(387400806,116137553032395516978494698088029757398104470184189505660905981095357650540),(387400780,38712309527173320232641235221790352166553524272475871878681761905083327108),(387400779,38711685086164827281153049952946261141353705784007858401782078313274351016),(387400077,38711774291817620071419285303111326438178287733539497448353428608334733488),(387400051,89205447229918299846284321480975149911072207221633736360339004047388),(387400050,38711417469000885564693851581241014105109072901485732963459993518396401704),(386889804,38712131113812102616585059506240834660452602899692801396133859920407258124),(386889778,(-267616547252626865927918808027247124404093946082314044070973068477248)),(386889777,38712577144131698129746929583621977288463672550174809858160460901395146026),(386889751,267616547252626865927918808027247124404093946082314044070973068477248),(386889075,38712398735909565576294104223200111854554145652984512506243647146117605196),(386889049,(-267618397321316729140612817363013805274533738666404841238457926979392)),(386889048,77427295259492969185134387525522240661905932290821457820853556893515763988),(386889022,1338090753231246629239539097941738400258357444667581361252424652230272),(386888319,38712577144131698129746929583621977288463672550174809858160460901395146026),(386888293,267616547252626865927918808027247124404093946082314044070973068477248),(386870121,38711417469000885564693851581241014105109072901485732963459993518396401704),(386870095,38711417469000885564693851581241014105109072901485732963459993518396401704),(386870094,38711595880100908273259933215727560377083565923224593643767704152460831564),(386870068,(-89205447229918299846284321480975149911072207221633736360339004047388)),(386869392,38711685086164827281153049952946261141353705784007858401782078313274351016),(386869366,38711685086164827281153049952946261141353705784007858401782078313274351016),(386869365,77424529850955047793149105970553062492567390203893854868896660729573893400),(386869339,(-446029908470242922103634357544753225325466729152796591972957744546232)),(386868636,38711595880100908273259933215727560377083565923224593643767704152460831564),(386868610,(-89205447229918299846284321480975149911072207221633736360339004047388)),(373603779,38711685085548138191559779500049041352233476995431815277504064491464878952),(373603778,89205447229918299846284321480975149911072207221633736360339004047388),(373603753,38711328263553655646394005296919533129959161829278511329723633179392354316),(373603752,38712487939301157301040353752197716102433990266543631348702114384200570702),(373603726,89205447229918299846284321480975149911072207221633736360339004047388),(373603050,38711952704562148597882190565763624155158980317746524806623316771201330408),(373603049,38712309527173320232641235221790352166553524272475871878681761905083327108),(373603024,38711595880100908273259933215727560377083565923224593643767704152460831564),(373603023,154852984797707100095983446628472739726295479639598534305507381252220080948),(373603022,38711595880100908273259933215727560377083565923224593643767704152460831564),(373602997,38712309527173320232641235221790352166553524272475871878681761905083327108),(373602996,38711952704562148597882190565763624155158980317746524806623316771201330408),(373602320,89205447229918299846284321480975149911072207221633736360339004047388),(373602294,38712487939301157301040353752197716102433990266543631348702114384200570702),(373602293,38711328263553655646394005296919533129959161829278511329723633179392354316),(373602268,89205447229918299846284321480975149911072207221633736360339004047388),(373602267,38711685085548138191559779500049041352233476995431815277504064491464878952),(373584096,38711328263553655646394005296919533129959161829278511329723633179392354316),(373584070,38711239058311988126367536389778065707920324063499727948586910907575313514),(373584069,38711685085548138191559779500049041352233476995431815277504064491464878952),(373584043,89205241667520026468907141467422038837765778783381136722271817040802),(373583367,38711595880100908273259933215727560377083565923224593643767704152460831564),(373583341,38711506674242553084720320488382481527147910667264516344596715790213442506),(373583340,116137285408447963538952211269724557287131984126851735209605023615645108410),(373583314,38712220319670457805124672233585913510388258155652878695304848282654647182),(373583313,38711595880100908273259933215727560377083565923224593643767704152460831564),(373582611,38711685085548138191559779500049041352233476995431815277504064491464878952),(373582585,89205241667520026468907141467422038837765778783381136722271817040802),(373582584,38711328263553655646394005296919533129959161829278511329723633179392354316),(373072338,(-267616547252626865927918808027247124404093946082314044070973068477248)),(373072312,89205447229918299846284321480975149911072207221633736360339004047388),(373072311,(-356823022296904998811099050325886180288138482202737493073157125338370)),(373072285,(-89205447229918299846284321480975149911072207221633736360339004047388)),(373071609,(-267618397321316729140612817363013805274533738666404841238457926979392)),(373071583,89206063919007893116737218700764270139860783264758014374160813519452),(373071582,(-981273692288418817177316465845769898212313845318078096708356999228228)),(373071556,(-446029908470242922103634357544753225325466729152796591972957744546232)),(373070853,(-356823022296904998811099050325886180288138482202737493073157125338370)),(373070827,(-89205447229918299846284321480975149911072207221633736360339004047388)),(373052655,38711417469000885564693851581241014105109072901485732963459993518396401704),(373052629,38711506674242553084720320488382481527147910667264516344596715790213442506),(373052628,38711595880100908273259933215727560377083565923224593643767704152460831564),(373052602,(-178410688897438326315191462948397188748837986005014873082610821088190)),(373051926,38711685086164827281153049952946261141353705784007858401782078313274351016),(373051900,38711774292023182469692662680291339991289361039967935700953066675521740074),(373051899,77424529850955047793149105970553062492567390203893854868896660729573893400),(373051873,(-892058789122336460527460752949489341268861171432833256034477117273660)),(373051170,38711595880100908273259933215727560377083565923224593643767704152460831564),(373051144,(-178410688897438326315191462948397188748837986005014873082610821088190)),(14369345,178411100022708566081634486546271974493021738860680307710634064429860),(14369319,(-178411922274196432729464563779614205795116743342057185362523060908510)),(14368616,892060844761003707135904740396985174932890715514784769279466907684040),(14368590,(-356830011469131569239783430695820967912305651928731649513684969493500)),(14368589,(-356824255676505268753340162441863740929789698743704012226820174368450)),(14368563,(-178412333402308836023875598662249535134672955401646826864297113459940)),(14367887,178411100022708566081634486546271974493021738860680307710634064429860),(14367861,(-178411922274196432729464563779614205795116743342057185362523060908510)),(14367860,(-356821788920146892396825949494669163241859724865695180793244885518050)),(14367834,(-178411100022708566081634486546271974493021738860680307710634064429860)),(14349662,178411100022708566081634486546271974493021738860680307710634064429860),(14349636,713646866848140027797996189169875135473744428090776070671954056365150),(14348933,892060844761003707135904740396985174932890715514784769279466907684040),(14348907,1962549645800166877617945143077612254686386833394183643320959599649660),(14348906,(-178412333402308836023875598662249535134672955401646826864297113459940)),(14348880,535237411335986305030394655188463665305196021252457634704535729794240),(14348204,178411100022708566081634486546271974493021738860680307710634064429860),(14348178,713646866848140027797996189169875135473744428090776070671954056365150),(14348177,(-178411100022708566081634486546271974493021738860680307710634064429860)),(14348151,535233711194343325126290513274283369036976468207752366155767946426560),(13837905,38711595880100908273259933215727560377083565923224593643767704152460831564),(13837904,267616547252626865927918808027247124404093946082314044070973068477248),(13837878,38712309527584445502881001664813950041339268456228727544116389928326668778),(13837176,38711863498498229589989073828544923390888840456963260048608942610387810956),(13837175,38713380001173735033051042832206644743494893931151269687155557558100949738),(13837149,116139337171763560135523269147883661529596797556105012790173214325410110430),(13837148,38711774292023182469692662680291339991289361039967935700953066675521740074),(13837122,38711863498498229589989073828544923390888840456963260048608942610387810956),(13836446,267616547252626865927918808027247124404093946082314044070973068477248),(13836420,38712309527584445502881001664813950041339268456228727544116389928326668778),(13836419,38711506674242553084720320488382481527147910667264516344596715790213442506),(13836393,38711595880100908273259933215727560377083565923224593643767704152460831564),(13818222,38711952704562148597882190565763624155158980317746524806623316771201330408),(13818221,267617163941716459198371705247036244632882522125438322084794877949312),(13818196,38711595880100908273259933215727560377083565923224593643767704152460831564),(13818195,38713826037454691728816668470140544696662328388943211831291775177436747118),(13818169,267617163941716459198371705247036244632882522125438322084794877949312),(13817493,38712220325426244747091553328037316459457302033243437993024173618004285032),(13817492,38713469211348939428267695751834239658762405447024803588601293323528303372),(13817467,38711863498498229589989073828544923390888840456963260048608942610387810956),(13817466,154857266771001221966556815184597298738832025780141932121971595638043642612),(13817465,38711863498498229589989073828544923390888840456963260048608942610387810956),(13817440,38713469211348939428267695751834239658762405447024803588601293323528303372),(13817439,38712220325426244747091553328037316459457302033243437993024173618004285032),(13816763,267617163941716459198371705247036244632882522125438322084794877949312),(13816737,38713826037454691728816668470140544696662328388943211831291775177436747118),(13816736,38711595880100908273259933215727560377083565923224593643767704152460831564),(13816711,267617163941716459198371705247036244632882522125438322084794877949312),(13816710,38711952704562148597882190565763624155158980317746524806623316771201330408),(551879,(-89206475044278132883180242298639055884044536120423449002184056861122)),(551853,38712041910420503786421803293108703005094635573706602105794305133448719466),(551150,(-446035047572832242204680698541328672265466607524653942850158220403908)),(551124,77425421927011558429856682748303445402666451115804706909500814059399262100),(551123,38712131117512244259564963610382748840748871119245846101402408688190625804),(551097,38712131117512244259564963610382748840748871119245846101402408688190625804),(550421,(-89206475044278132883180242298639055884044536120423449002184056861122)),(550395,38712041910420503786421803293108703005094635573706602105794305133448719466),(550394,38711863497264849989719131587432807413328198805746719082089788947338780876),(550368,38711863497264849989719131587432807413328198805746719082089788947338780876),(532196,446030319595513161870077381142628011069650482008462026600980987887902),(532170,38713736830979640345266778605763718650128321631980010959961685444504312844),(531467,2230164959673193473603622838988881818448829562935531168238269619096828),(531441,77430149912535540812402402281479416306785806664636580563209260775794093912),(531440,(-446033403062277398890647745976468167940993275502292071106942482544958)),(531414,38713380011657519189334646190820572790734073759512026882864835479597383434),(530738,446030319595513161870077381142628011069650482008462026600980987887902),(530712,38713736830979640345266778605763718650128321631980010959961685444504312844),(530711,(-446030319595513161870077381142628011069650482008462026600980987887902)),(530685,38713112382776413716321902219389281729689619397412603282314319100173970346),(20439,77423905407274228505901168437517912543637090195700465522449466057544158672),(20438,446030936284602755140530278362417131298439058051586304614802797359966),(20412,77425154300391658285617403314162858037501261429645680036737394535019629370),(19710,77424440649002408014549633675638766064476313013272548852440956467008430288),(19709,77427027644179111790478739515058426727713933727417081321849950646274231892),(19683,232280190910955632874543990641993623377141248773734704065347286937401909132),(19682,77424262234407795166283178051745035245442986109947772554852589756505416152),(19656,77424440649002408014549633675638766064476313013272548852440956467008430288),(18980,446030936284602755140530278362417131298439058051586304614802797359966),(18954,77425154300391658285617403314162858037501261429645680036737394535019629370),(18953,77423726993913010889844992721968395037536168822917395039901564072868089688),(18927,77423905407274228505901168437517912543637090195700465522449466057544158672),(756,193565026708127603882405249921581442731390115213305136411301686385668800414),(755,981274720108462987094263827582480058896700206548109446690019548491306),(730,116137285408447963538952211269724557287131984126851735209605023615645108410),(729,232286703036464281659654848999667699162797314569457642040921543792218404912),(703,981274720108462987094263827582480058896700206548109446690019548491306),(27,193566364848833182873069489940714468675662613334268051158663868808172572606),(26,116143797558213329171058940863362074860960668836114860989404413319567750894),(1,116138088280907330000246893459712568723453952359737569273754421173532932890),(0,387154228961995301299141284549939250833612227885556452257031827684669617812)]
def codeData:List (List ℤ):=[[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,(-729),0,0,0,0,0,0,0,0,0,0],[0,729,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,27,0,0,0,0,0,0,0,0],[0,0,0,(-27),0,0,(-27),0,0,0,0,0,0],[0,0,0,0,0,0,(-1),(-1),0,0,0,0,0],[0,0,0,0,27,1,0,0,0,531441,0,0,0],[0,0,0,0,0,1,0,0,19683,0,0,0,0],[0,0,0,0,0,0,0,(-19683),0,531441,14348907,0,0],[0,0,0,0,0,0,(-531441),0,(-531441),0,0,0,0],[0,0,0,0,0,0,0,0,(-14348907),0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,(-387420489)],[0,0,0,0,0,0,0,0,0,0,0,387420489,0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2,3]),8191),((1,[0,1,2]),8191),((2,[0,1,2,3,4]),8191),((3,[0,2,3,4,6,9,12]),8189),((4,[2,3,4,5,6]),8188),((5,[4,5,6,7]),8184),((6,[3,4,5,6,7,8,9]),8184),((7,[5,6,7,8]),8168),((8,[6,7,8,9,10]),8136),((9,[3,6,8,9,10,11,12]),8008),((10,[8,9,10,11]),7944),((11,[9,10,11,12]),7688),((12,[3,9,11,12]),6664)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187),(8,8183)],[(3,8188),(5,8186),(6,8185),(9,8182),(10,8181),(12,8179)],[(7,8184),(11,8180),(13,8178),(14,8177),(19,8172),(21,8170),(22,8169),(25,8166),(26,8165),(28,8163)],[(15,8176),(23,8168),(27,8164),(30,8161),(71,8120),(75,8116),(78,8113),(83,8108),(86,8105),(90,8101),(519,7672),(523,7668),(526,7665),(531,7660),(534,7657),(538,7653),(4103,4088),(4107,4084),(4110,4081),(4115,4076),(4118,4073),(4122,4069)],[(31,8160),(47,8144),(55,8136),(59,8132),(79,8112),(87,8104),(91,8100),(103,8088),(107,8084),(115,8076),(527,7664),(535,7656),(539,7652),(551,7640),(555,7636),(563,7628),(583,7608),(587,7604),(595,7596),(4111,4080),(4119,4072),(4123,4068),(4135,4056),(4139,4052),(4147,4044),(4167,4024),(4171,4020),(4179,4012)],[(63,8128),(95,8096),(111,8080),(119,8072),(159,8032),(175,8016),(183,8008),(207,7984),(215,7976),(231,7960),(543,7648),(559,7632),(567,7624),(591,7600),(599,7592),(615,7576),(655,7536),(663,7528),(679,7512),(711,7480),(4127,4064),(4143,4048),(4151,4040),(4175,4016),(4183,4008),(4199,3992),(4239,3952),(4247,3944),(4263,3928),(4295,3896)],[(127,8064),(191,8000),(223,7968),(239,7952),(247,7944),(319,7872),(351,7840),(367,7824),(375,7816),(415,7776),(431,7760),(439,7752),(463,7728),(471,7720),(487,7704),(575,7616),(607,7584),(623,7568),(631,7560),(671,7520),(687,7504),(695,7496),(719,7472),(727,7464),(743,7448),(799,7392),(815,7376),(823,7368),(847,7344),(855,7336),(871,7320),(911,7280),(919,7272),(935,7256),(967,7224),(4159,4032),(4191,4000),(4207,3984),(4215,3976),(4255,3936),(4271,3920),(4279,3912),(4303,3888),(4311,3880),(4327,3864),(4383,3808),(4399,3792),(4407,3784),(4431,3760),(4439,3752),(4455,3736),(4495,3696),(4503,3688),(4519,3672),(4551,3640),(4639,3552),(4655,3536),(4663,3528),(4687,3504),(4695,3496),(4711,3480),(4751,3440),(4759,3432),(4775,3416),(4807,3384)],[(255,7936),(383,7808),(447,7744),(479,7712),(503,7688),(639,7552),(703,7488),(735,7456),(759,7432),(831,7360),(863,7328),(887,7304),(927,7264),(951,7240),(983,7208),(4223,3968),(4287,3904),(4319,3872),(4343,3848),(4415,3776),(4447,3744),(4471,3720),(4511,3680),(4535,3656),(4567,3624),(4671,3520),(4703,3488),(4727,3464),(4767,3424),(4791,3400),(4823,3368),(4895,3296),(4919,3272),(4951,3240),(5015,3176)],[(511,7680),(767,7424),(895,7296),(959,7232),(1015,7176),(1279,6912),(1407,6784),(1471,6720),(1527,6664),(1663,6528),(1727,6464),(1783,6408),(1855,6336),(1911,6280),(1975,6216),(4351,3840),(4479,3712),(4543,3648),(4599,3592),(4735,3456),(4799,3392),(4855,3336),(4927,3264),(4983,3208),(5047,3144),(5247,2944),(5311,2880),(5367,2824),(5439,2752),(5495,2696),(5559,2632),(5695,2496),(5751,2440),(5815,2376),(5943,2248)],[(1023,7168),(1535,6656),(1791,6400),(1983,6208),(2039,6152),(2559,5632),(2815,5376),(3007,5184),(3063,5128),(3327,4864),(3519,4672),(3575,4616),(3775,4416),(3831,4360),(4023,4168),(4607,3584),(4863,3328),(5055,3136),(5111,3080),(5375,2816),(5567,2624),(5623,2568),(5823,2368),(5879,2312),(6071,2120),(6399,1792),(6591,1600),(6647,1544),(6847,1344),(6903,1288),(7095,1096),(7359,832),(7415,776),(7607,584),(7863,328)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(4087,4104),(5119,3072),(5631,2560),(5887,2304),(6135,2056),(6655,1536),(6911,1280),(7159,1032),(7423,768),(7671,520),(7927,264)],[(4095,4096),(6143,2048),(7167,1024),(7679,512),(8183,8)],[(8191,0)]]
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
end SevenPatch34
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch59
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,(-1))}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),(0,(-3),false),(0,(-2),false),(0,(-2),true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,(-3),false),(1,(-3),true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true),(2,(-2),false),(2,(-2),true),(2,(-1),true)]
def lidx:Fin 13→Fin 26:=![2,4,7,9,11,13,15,17,19,21,22,24,25]
def ridx:Fin 13→Fin 26:=![5,14,6,16,23,0,8,18,1,10,3,12,20]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[5,8],[8,10],[0,2],[2,5,6],[6,8,9],[9,10,11],[0,1],[1,2,3],[3,6,7],[7,9,12],[11,12],[3,4],[4,7]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2],[0,1,2,3],[0,1,2,3,5,6],[1,2,3,4,6,7],[3,4,7],[2,5,6,8],[2,3,5,6,7,8,9],[3,4,6,7,9,12],[5,6,8,9,10],[6,7,8,9,10,11,12],[8,9,10,11],[9,10,11,12],[7,9,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,6,2,0,0,0,0,0,0,0,0,0,0],[6,0,7,7,0,0,0,0,0,0,0,0,0],[2,7,0,7,0,3,3,0,0,0,0,0,0],[0,7,7,0,11,0,8,8,0,0,0,0,0],[0,0,0,11,0,0,0,12,0,0,0,0,0],[0,0,3,0,0,0,3,0,0,0,0,0,0],[0,0,3,8,0,3,0,8,4,4,0,0,0],[0,0,0,8,12,0,8,0,0,9,0,0,9],[0,0,0,0,0,0,4,0,0,4,1,0,0],[0,0,0,0,0,0,4,9,4,0,5,5,9],[0,0,0,0,0,0,0,0,1,5,0,5,0],[0,0,0,0,0,0,0,0,0,5,5,0,10],[0,0,0,0,0,0,0,9,0,9,0,10,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([2,2,3,3,2,2,3,3,3,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,9),(1,11),(14,15),(16,17),(18,19),(20,21),(23,24)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,13),(13,3),(3,4),(4,1),(1,2),(2,0)],[(12,13),(13,3),(3,4),(4,1)],[(12,13),(13,3),(3,4),(4,1),(1,2)],[(12,13),(13,3)],[(12,13),(13,3),(3,4)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7)],[(12,13),(13,10),(10,11),(11,8)],[(12,13),(13,10),(10,11),(11,8),(8,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,17),(17,14)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5),(5,15)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,17)],[(12,13),(13,10),(10,21),(21,18)],[(12,13),(13,10),(10,11),(11,8),(8,19)],[(12,22),(22,20)],[(12,13),(13,10),(10,21)],[(12,22)],[(12,13),(13,10),(10,21),(21,18),(18,25),(25,23)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16),(16,24)],[(12,13),(13,10),(10,21),(21,18),(18,25)]]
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
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(387440172,551124,386889048,2),(14880321,531441,14348880,2),(551150,19709,531441,2),(531440,(-27),531467,2)],[(387440172,551124,386889048,22),(14880321,531441,14348880,26),(551150,19709,531441,20),(531440,(-27),531467,24)],[(401789079,14900031,386889048,2),(401769369,14880348,386889021,2),(387440901,551853,386889048,2),(387440172,551124,386889048,92),(387440171,551097,386889074,2),(387440145,551124,386889021,2),(387420488,14880347,372540141,2),(14900057,551124,14348933,2),(14900030,551124,14348906,2),(14900004,551124,14348880,2),(14880321,531441,14348880,126),(551879,20438,531441,2),(551150,19709,531441,76),(531440,(-27),531467,108)],[(401789079,14880348,386908731,14),(401769369,14880348,386889021,18),(387440901,532170,386908731,16),(387440172,531441,386908731,182),(387440171,19682,387420489,14),(387440145,19656,387420489,12),(387420488,531467,386889021,16),(14900057,531467,14368590,12),(14900030,19682,14880348,14),(14900004,19656,14880348,12),(14881050,532170,14348880,2),(14880321,531441,14348880,286),(14879592,(-756),14880348,2),(551879,20412,531467,14),(551150,19709,531441,136),(532169,702,531467,2),(531440,(-27),531467,228),(530711,(-756),531467,2)],[(401789808,14880348,386909460,2),(401789079,14880348,386908731,32),(401769369,14880348,386889021,52),(387440901,20412,387420489,42),(387440900,532143,386908757,2),(387440874,20412,387420462,2),(387440172,531441,386908731,172),(387440171,19709,387420462,34),(387440145,19683,387420462,24),(387420488,(-1),387420489,42),(14900786,19709,14881077,2),(14900759,551853,14348906,2),(14900733,532143,14368590,2),(14900057,19709,14880348,24),(14900030,551124,14348906,34),(14900004,531414,14368590,24),(14881050,702,14880348,10),(14880321,531441,14348880,308),(14879592,(-756),14880348,10),(551879,20412,531467,32),(551150,19709,531441,114),(532169,702,531467,10),(531440,(-1),531441,226),(530711,(-756),531467,10)],[(401789808,551124,401238684,8),(401789079,14880348,386908731,26),(401770098,532143,401237955,2),(401769369,14348880,387420489,54),(401768640,14348178,387420462,2),(387440901,532170,386908731,40),(387440900,(-14328495),401769395,8),(387440874,532170,386908704,6),(387440172,19683,387420489,70),(387440171,19656,387420515,32),(387440145,20385,387419760,7),(387440145,19683,387420462,11),(387421217,532170,386889047,2),(387420488,531414,386889074,40),(387419759,(-1),387419760,2),(14900786,532170,14368616,6),(14900759,20412,14880347,8),(14900733,551097,14349636,6),(14900057,551124,14348933,18),(14900030,551124,14348906,32),(14900004,20385,14879619,18),(14881050,(-386888345),401769395,7),(14881050,532170,14348880,7),(14880321,531441,14348880,138),(14879592,531414,14348178,14),(551879,26,551853,26),(551150,19683,531467,21),(551150,26,551124,17),(532169,26,532143,14),(531440,(-1),531441,88),(530711,(-1),530712,14)],[(401789808,532170,401257638,4),(401789808,730,401789078,2),(401789079,14348152,387440927,6),(401770098,532170,401237928,4),(401769369,531414,401237955,14),(401768640,14348178,387420462,4),(387440901,20439,387420462,10),(387440900,20411,387420489,8),(387440874,551852,386889022,4),(387440172,530712,386909460,10),(387440171,19682,387420489,8),(387440145,531441,386908704,4),(387421217,532143,386889074,4),(387420488,(-730),387421218,8),(387419759,(-14349636),401769395,4),(14900786,532196,14368590,4),(14900759,551124,14349635,6),(14900759,20411,14880348,2),(14900733,(-386888345),401789078,4),(14900057,551124,14348933,3),(14900057,20439,14879618,1),(14900030,551124,14348906,1),(14900030,19683,14880347,7),(14900004,530712,14369292,4),(14881050,(-372540141),387421191,4),(14880321,(-27),14880348,18),(14879592,531414,14348178,4),(551879,20412,531467,4),(551150,20438,530712,4),(532169,702,531467,4),(531440,(-14348907),14880347,8),(530711,(-401238684),401769395,4)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 221241 14 [(401789834,49852578732061225520003732352688073473896092724827896296031005844374391904),(401789808,(-337996060561979516228701870938436606381120580498246193278716826448400)),(401789807,49852691397075252677095016354999575996214896841231083504578709846611391426),(401789781,112665268647140293253549805987760175450176939109273773280007877899256),(401789105,49852916728885649750865164183783641717610174268658825814156191986522755104),(401789079,(-337998352150459860535474988176471615899965019233727389190224711668400)),(401789078,49853029394663537432996855333537089871722301095897027578028486693234304726),(401789052,112666032509391638456679030617567283150600189540545705187433199814056),(401770151,49852466066792578379710478802882085713720642547888787022257725836496492648),(401770125,49853029393135814656611245056870514432821277961811581750771988563437839826),(401770124,49852466066792578379710478802882085713720642547888787022257725836496492648),(401770098,(-225330282674297384537552117490282494254293342296482320984010114898778)),(401769422,99705946122530704949314846840601616544368128880769500055027195248794245296),(401769396,99708086777912256575087813441918410796098521719517862876773527981002654652),(401769395,99705946122530704949314846840601616544368128880769500055027195248794245296),(401769369,(-788661972944607400831132556307914406454819874718346544154504534395756)),(401768693,49852466066792578379710478802882085713720642547888787022257725836496492648),(401768667,49853029393135814656611245056870514432821277961811581750771988563437839826),(401768666,49852466066792578379710478802882085713720642547888787022257725836496492648),(401768640,(-225330282674297384537552117490282494254293342296482320984010114898778)),(401258393,49852466066792578379710478802882085713720642547888787022257725836496492648),(401258367,49852916728121787499519961054559011910502473845408394542224284561200840304),(401258366,49852353401778551222619194800570583191401838431485599813710021834259493126),(401258340,49852466066792578379710478802882085713720642547888787022257725836496492648),(401257664,49852804062853140359226707504753024150327023668469285268451004553322941048),(401257638,49853254727237800210725699658771818189226074233678059541545382211234423504),(401257637,49852691397075252677095016354999575996214896841231083504578709846611391426),(401257611,49852804062853140359226707504753024150327023668469285268451004553322941048),(401238710,49852466066792578379710478802882085713720642547888787022257725836496492648),(401238684,99706284118591266928831075542472554980974510001349998301220473965620693696),(401238683,49852353401778551222619194800570583191401838431485599813710021834259493126),(401238658,49852466066792578379710478802882085713720642547888787022257725836496492648),(401238657,49852691397075252677095016354999575996214896841231083504578709846611391426),(401237981,99705946122530704949314846840601616544368128880769500055027195248794245296),(401237955,199415948233689746792131098755574862001433862190278132714299416482565700992),(401237954,99705720790211067333706261411870090429036174803042665255350698410049231252),(401237929,99705946122530704949314846840601616544368128880769500055027195248794245296),(401237928,99706734784503649556715677973157924458774583700644218401571349753328641052),(401237252,49852466066792578379710478802882085713720642547888787022257725836496492648),(401237226,99706284118591266928831075542472554980974510001349998301220473965620693696),(401237225,49852353401778551222619194800570583191401838431485599813710021834259493126),(401237200,49852466066792578379710478802882085713720642547888787022257725836496492648),(401237199,49852691397075252677095016354999575996214896841231083504578709846611391426),(387440927,49853142059677564590088139335848592394041105212300214786576190695471304248),(387440901,(-563330162547533630683303772242193011177392446976036966672364623032078)),(387440900,(-450661074589136607512704182440958925185236983685454740982719063447922)),(387440874,(-225330791914839222975152064950676430930943641388972419998708948549144)),(387440198,49853480060321308709222975152761787351526862180554893560806709756895532648),(387440172,(-563333981884685010568224046188361858387203993853069575429274747261978)),(387440171,(-450664130038141992226624741624625728026792257435491261484931423218022)),(387440145,(-225332319641068222078795957558904332749364829693181684002791511854344)),(387421244,49853029393135814656611245056870514432821277961811581750771988563437839826),(387421218,49854043385900674103235051341491773023658663725327689069736141776920784726),(387421217,(-225330282674297384537552117490282494254293342296482320984010114898778)),(387421191,450661074589136607512704182440958925185236983685454740982719063447922),(387420515,99707072786675119904849617433963727644162159090087201385065872897316174652),(387420489,99710790788409335055795143959876867461850292356751679693641685392681886052),(387420488,(-450665148520376539399301460739670692373276043788828418968362386032556)),(387420462,1577325728244633980720897492012452655892096600479274878675066419027644),(387419786,49853029393135814656611245056870514432821277961811581750771988563437839826),(387419760,49854043385900674103235051341491773023658663725327689069736141776920784726),(387419759,(-225330282674297384537552117490282494254293342296482320984010114898778)),(387419733,450661074589136607512704182440958925185236983685454740982719063447922),(386909487,49852804062853140359226707504753024150327023668469285268451004553322941048),(386909486,99706284118591266928831075542472554980974510001349998301220473965620693696),(386909460,149561566835432731083198050652807719267818850246538218900639894202351976934),(386909459,49852691397075252677095016354999575996214896841231083504578709846611391426),(386909433,49852804062853140359226707504753024150327023668469285268451004553322941048),(386908758,49853142061205290819087242979741200621942923633488518995840194778034609448),(386908757,99706960119878749988170753607491164445085685779062646284036094759641810496),(386908731,149562580851877456700093613903309810463446548184228295751468037604085601634),(386908730,49853029394663537432996855333537089871722301095897027578028486693234304726),(386908704,49853142061205290819087242979741200621942923633488518995840194778034609448),(386889804,49853029394663537432996855333537089871722301095897027578028486693234304726),(386889803,99706284118591266928831075542472554980974510001349998301220473965620693696),(386889778,49852691397075252677095016354999575996214896841231083504578709846611391426),(386889777,249271005617702328185567259993180812732917783237149399284976365195655965718),(386889776,49852691397075252677095016354999575996214896841231083504578709846611391426),(386889751,99706284118591266928831075542472554980974510001349998301220473965620693696),(386889750,49853029394663537432996855333537089871722301095897027578028486693234304726),(386889075,99707410788846614421324827379816314910799984737865438427316554081826777652),(386889074,199414596242572728254103270059931613699119443015843223720293149762776907392),(386889049,99706396787679225325854246142062356215060502156813288883446163611180277852),(386889048,498551137376532837524847871588084054148293504043861617414117951382741612036),(386889047,99706396787679225325854246142062356215060502156813288883446163611180277852),(386889022,199414596242572728254103270059931613699119443015843223720293149762776907392),(386889021,99707410788846614421324827379816314910799984737865438427316554081826777652),(386888346,49853029394663537432996855333537089871722301095897027578028486693234304726),(386888345,99706284118591266928831075542472554980974510001349998301220473965620693696),(386888320,49852691397075252677095016354999575996214896841231083504578709846611391426),(386888319,249271005617702328185567259993180812732917783237149399284976365195655965718),(386888318,49852691397075252677095016354999575996214896841231083504578709846611391426),(386888293,99706284118591266928831075542472554980974510001349998301220473965620693696),(386888292,49853029394663537432996855333537089871722301095897027578028486693234304726),(372560580,49852466066792578379710478802882085713720642547888787022257725836496492648),(372560579,49852466066792578379710478802882085713720642547888787022257725836496492648),(372560553,49852916728121787499519961054559011910502473845408394542224284561200840304),(372559851,49852804062853140359226707504753024150327023668469285268451004553322941048),(372559850,49852804062853140359226707504753024150327023668469285268451004553322941048),(372559824,49853254727237800210725699658771818189226074233678059541545382211234423504),(372540897,49852691397075252677095016354999575996214896841231083504578709846611391426),(372540896,49852466066792578379710478802882085713720642547888787022257725836496492648),(372540871,49852353401778551222619194800570583191401838431485599813710021834259493126),(372540870,99706284118591266928831075542472554980974510001349998301220473965620693696),(372540844,49852466066792578379710478802882085713720642547888787022257725836496492648),(372540168,99706734784503649556715677973157924458774583700644218401571349753328641052),(372540167,99705946122530704949314846840601616544368128880769500055027195248794245296),(372540142,99705720790211067333706261411870090429036174803042665255350698410049231252),(372540141,199415948233689746792131098755574862001433862190278132714299416482565700992),(372540115,99705946122530704949314846840601616544368128880769500055027195248794245296),(372539439,49852691397075252677095016354999575996214896841231083504578709846611391426),(372539438,49852466066792578379710478802882085713720642547888787022257725836496492648),(372539413,49852353401778551222619194800570583191401838431485599813710021834259493126),(372539412,99706284118591266928831075542472554980974510001349998301220473965620693696),(372539386,49852466066792578379710478802882085713720642547888787022257725836496492648),(14900786,(-225330791914839222975152064950676430930943641388972419998708948549144)),(14900760,675992884986210377660532966506680320462664411427764318464858974811600),(14900759,(-450661074589136607512704182440958925185236983685454740982719063447922)),(14900733,(-225330791914839222975152064950676430930943641388972419998708948549144)),(14900057,(-225332319641068222078795957558904332749364829693181684002791511854344)),(14900031,675997468168349996267648008763201199838512085608292355705203572591600),(14900030,(-450664130038141992226624741624625728026792257435491261484931423218022)),(14900004,(-225332319641068222078795957558904332749364829693181684002791511854344)),(14881103,49852804062853140359226707504753024150327023668469285268451004553322941048),(14881077,49853367393015687892857390808525266343338201060916261305417676917945973126),(14881076,49852804062853140359226707504753024150327023668469285268451004553322941048),(14881050,(-225331810397073770147828784065721395277427427742309577482139911363678)),(14880374,99707298115939311967686982309362102881692066899643144530229373476468258896),(14880348,99710114790941166705798876311868104260650453844666071401285980189109294452),(14880347,99707298115939311967686982309362102881692066899643144530229373476468258896),(14880321,(-1014002695111871856191514420534134640505715137595371126888600442964700)),(14879645,49852804062853140359226707504753024150327023668469285268451004553322941048),(14879619,49853367393015687892857390808525266343338201060916261305417676917945973126),(14879618,49852804062853140359226707504753024150327023668469285268451004553322941048),(14879592,(-225331810397073770147828784065721395277427427742309577482139911363678)),(14369345,49852804062853140359226707504753024150327023668469285268451004553322941048),(14369319,49853254727237800210725699658771818189226074233678059541545382211234423504),(14369318,49852691397075252677095016354999575996214896841231083504578709846611391426),(14369292,49852804062853140359226707504753024150327023668469285268451004553322941048),(14368616,49853142061205290819087242979741200621942923633488518995840194778034609448),(14368590,49853592728645422118007423557583278233580688299890880647603915967981566704),(14368589,49853029394663537432996855333537089871722301095897027578028486693234304726),(14368563,49853142061205290819087242979741200621942923633488518995840194778034609448),(14349662,99705946122530704949314846840601616544368128880769500055027195248794245296),(14349636,199415610237629184812614870053703923564827481069697634468106137765739252592),(14349635,99705720790211067333706261411870090429036174803042665255350698410049231252),(14349610,99705946122530704949314846840601616544368128880769500055027195248794245296),(14349609,99707072780564211536231906675028862895380964821224716647764628470155089452),(14348933,199414934237105564004620395117909943907824005715235417757222424397040050592),(14348907,448696981305757607245629664198673892166372933839503648636578872325457377888),(14348906,199414483565591481900942059583980767011159023876331151760219691592182932504),(14348881,199414934237105564004620395117909943907824005715235417757222424397040050592),(14348880,249273033632513605244207173172338350955477634815254229760727049579723039552),(14348204,99705946122530704949314846840601616544368128880769500055027195248794245296),(14348178,199415610237629184812614870053703923564827481069697634468106137765739252592),(14348177,99705720790211067333706261411870090429036174803042665255350698410049231252),(14348152,99705946122530704949314846840601616544368128880769500055027195248794245296),(14348151,99707072780564211536231906675028862895380964821224716647764628470155089452),(14329224,49853592728645422118007423557583278233580688299890880647603915967981566704),(14329198,49853142061205290819087242979741200621942923633488518995840194778034609448),(14329197,49853142061205290819087242979741200621942923633488518995840194778034609448),(14328495,49853254727237800210725699658771818189226074233678059541545382211234423504),(14328469,49852804062853140359226707504753024150327023668469285268451004553322941048),(14328468,49852804062853140359226707504753024150327023668469285268451004553322941048),(551879,(-225333338123302769251472676673949297095848616046518841486222474668878)),(551853,1126661598206491988494272750387826927865304343043783617190134995809622),(551852,450662093071371154685380901556003889531720770038791898466150026262456),(551826,450662093071371154685380901556003889531720770038791898466150026262456),(551150,(-225334865866794874836051025601632274448656927478504608914295886338778)),(551124,1126669236889426350272280583622819472683354517186353877909250717564722),(551123,450665148527281774188852051204296867089147255915110671702412060737256),(551097,450665148527281774188852051204296867089147255915110671702412060737256),(532196,49853367393015687892857390808525266343338201060916261305417676917945973126),(532170,49854381392655343854094078851796152185001149349567980357771329256354463026),(532169,(-225331810397073770147828784065721395277427427742309577482139911363678)),(532143,450664130038141992226624741624625728026792257435491261484931423218022),(531467,99708424795361075528799813815071528071864201336329174548093360779366222852),(531441,99713269505289598587682598849441720284011068865721826887291152240962208974),(531440,(-450671259452913498380545442388500723817803241527624476370830070187156)),(531414,2028007681843297710778122418707230628983308303759382394463118511240300),(530738,49853367393015687892857390808525266343338201060916261305417676917945973126),(530712,49854381392655343854094078851796152185001149349567980357771329256354463026),(530711,(-225331810397073770147828784065721395277427427742309577482139911363678)),(530685,450664130038141992226624741624625728026792257435491261484931423218022),(20439,49853592723298362190241928360642756625832455354258557787738660928060871904),(20438,99707636115309944662094690461069394398272313348448731594776047132142741830),(20412,149564383516036271486641901473514997861465838885753348622080611976933797922),(20411,49853480055738126569604368037719530830647486332880713032769469412297752648),(20385,49853592723298362190241928360642756625832455354258557787738660928060871904),(19710,49853930726997572577867959032571454705196588264910114374993106192693235104),(19709,99708312125763866232089922697717769028666021372251806811508416432531443330),(19683,149565397551577884839892670238652527120551635139737452636769230501261068022),(19682,49853818058673459169083510627749963823142762145574127288195899981607201048),(19656,49853930726997572577867959032571454705196588264910114374993106192693235104),(756,99708875448796971373173857127554879209343750007227715938322934441534255674),(755,199415610237629184812614870053703923564827481069697634468106137765739252592),(730,99707072780564211536231906675028862895380964821224716647764628470155089452),(729,548410588804306741990381355038790267401483123801450735059246726314409349896),(728,99707072780564211536231906675028862895380964821224716647764628470155089452),(703,199415610237629184812614870053703923564827481069697634468106137765739252592),(702,99708875448796971373173857127554879209343750007227715938322934441534255674),(27,249278103710408994569329252446892006590838085343638231523629170909446896084),(26,398837304567052316959765077641509614672695485500900234518285331962967540784),(1,199417187583727219147607474989813480734844057461951011582409255554109623704),(0,623212723136037010579052309237141748163539938696557412514638723045804960342)]
def codeData:List (List ℤ):=[[0,729,0,0,0,0,0,0,0,0,0,0,0],[(-729),0,0,19683,0,0,0,0,0,0,0,0,0],[0,0,0,19683,0,1,0,0,0,0,0,0,0],[0,(-19683),(-19683),0,387420489,0,0,531441,0,0,0,0,0],[0,0,0,(-387420489),0,0,0,0,0,0,0,0,0],[0,0,(-1),0,0,0,(-1),0,0,0,0,0,0],[0,0,0,0,0,1,0,531441,27,0,0,0,0],[0,0,0,(-531441),0,0,(-531441),0,0,0,0,0,14348907],[0,0,0,0,0,0,(-27),0,0,(-27),0,0,0],[0,0,0,0,0,0,0,0,27,0,0,0,14348907],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,(-14348907),0,(-14348907),0,0,0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2]),8191),((1,[0,1,2,3]),8191),((2,[0,1,2,3,5,6]),8191),((3,[1,2,3,4,6,7]),8190),((4,[3,4,7]),8188),((5,[2,5,6,8]),8188),((6,[2,3,5,6,7,8,9]),8188),((7,[3,4,6,7,9,12]),8184),((8,[5,6,8,9,10]),8160),((9,[6,7,8,9,10,11,12]),8128),((10,[8,9,10,11]),8064),((11,[9,10,11,12]),7808),((12,[7,9,11,12]),6784)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187)],[(3,8188),(5,8186),(6,8185),(9,8182),(10,8181),(12,8179)],[(7,8184),(11,8180),(13,8178),(14,8177),(35,8156),(37,8154),(38,8153),(41,8150),(42,8149),(44,8147),(67,8124),(69,8122),(70,8121),(73,8118),(74,8117),(76,8115)],[(15,8176),(23,8168),(27,8164),(29,8162),(39,8152),(43,8148),(45,8146),(51,8140),(53,8138),(57,8134),(71,8120),(75,8116),(77,8114),(83,8108),(85,8106),(89,8102),(99,8092),(101,8090),(105,8086),(135,8056),(139,8052),(141,8050),(163,8028),(165,8026),(169,8022),(195,7996),(197,7994),(201,7990)],[(31,8160),(47,8144),(55,8136),(59,8132),(79,8112),(87,8104),(91,8100),(107,8084),(115,8076),(143,8048),(151,8040),(155,8036),(167,8024),(171,8020),(179,8012),(199,7992),(203,7988),(211,7980),(227,7964)],[(63,8128),(95,8096),(111,8080),(119,8072),(123,8068),(159,8032),(175,8016),(183,8008),(187,8004),(207,7984),(215,7976),(219,7972),(231,7960),(235,7956),(243,7948),(287,7904),(303,7888),(311,7880),(315,7876),(335,7856),(343,7848),(347,7844),(363,7828),(371,7820),(399,7792),(407,7784),(411,7780),(423,7768),(427,7764),(435,7756),(455,7736),(459,7732),(467,7724),(483,7708)],[(127,8064),(191,8000),(223,7968),(239,7952),(247,7944),(251,7940),(319,7872),(351,7840),(367,7824),(375,7816),(379,7812),(415,7776),(431,7760),(439,7752),(443,7748),(463,7728),(471,7720),(475,7716),(487,7704),(491,7700),(499,7692),(575,7616),(607,7584),(623,7568),(631,7560),(635,7556),(671,7520),(687,7504),(695,7496),(699,7492),(719,7472),(727,7464),(731,7460),(743,7448),(747,7444),(755,7436),(799,7392),(815,7376),(823,7368),(827,7364),(847,7344),(855,7336),(859,7332),(875,7316),(883,7308),(911,7280),(919,7272),(923,7268),(935,7256),(939,7252),(947,7244),(967,7224),(971,7220),(979,7212),(995,7196)],[(255,7936),(383,7808),(447,7744),(479,7712),(495,7696),(503,7688),(639,7552),(703,7488),(735,7456),(751,7440),(759,7432),(831,7360),(863,7328),(879,7312),(887,7304),(927,7264),(943,7248),(951,7240),(975,7216),(983,7208),(999,7192),(4223,3968),(4287,3904),(4319,3872),(4335,3856),(4343,3848),(4415,3776),(4447,3744),(4463,3728),(4471,3720),(4511,3680),(4527,3664),(4535,3656),(4559,3632),(4567,3624),(4583,3608),(4671,3520),(4703,3488),(4719,3472),(4727,3464),(4767,3424),(4783,3408),(4791,3400),(4815,3376),(4823,3368),(4839,3352),(4895,3296),(4911,3280),(4919,3272),(4943,3248),(4951,3240),(5007,3184),(5015,3176),(5031,3160),(5063,3128)],[(511,7680),(767,7424),(895,7296),(959,7232),(991,7200),(1279,6912),(1407,6784),(1471,6720),(1503,6688),(1663,6528),(1727,6464),(1759,6432),(1855,6336),(1887,6304),(1951,6240),(4351,3840),(4479,3712),(4543,3648),(4575,3616),(4735,3456),(4799,3392),(4831,3360),(4927,3264),(4959,3232),(5023,3168),(5247,2944),(5311,2880),(5343,2848),(5439,2752),(5471,2720),(5535,2656),(5695,2496),(5727,2464),(5791,2400),(5919,2272)],[(1023,7168),(1535,6656),(1791,6400),(1919,6272),(1983,6208),(2559,5632),(2815,5376),(2943,5248),(3007,5184),(3327,4864),(3455,4736),(3519,4672),(3711,4480),(3775,4416),(3903,4288),(4607,3584),(4863,3328),(4991,3200),(5055,3136),(5375,2816),(5503,2688),(5567,2624),(5759,2432),(5823,2368),(5951,2240),(6399,1792),(6527,1664),(6591,1600),(6783,1408),(6847,1344),(6975,1216),(7295,896),(7359,832),(7487,704),(7743,448)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(3967,4224),(5119,3072),(5631,2560),(5887,2304),(6015,2176),(6655,1536),(6911,1280),(7039,1152),(7423,768),(7551,640),(7807,384)],[(4095,4096),(6143,2048),(7167,1024),(7679,512),(8063,128)],[(8191,0)]]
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
end SevenPatch59
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch60
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(1,1),(2,0)}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),(0,(-3),false),(0,(-2),false),(0,(-2),true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,(-3),false),(1,(-3),true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(1,1,true),(2,(-1),false),(2,(-1),true),(2,0,true)]
def lidx:Fin 13→Fin 26:=![0,1,3,5,6,8,10,12,14,16,18,20,23]
def ridx:Fin 13→Fin 26:=![7,15,17,9,19,2,11,4,13,21,24,25,22]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[3,5],[5,6,7],[7,8],[0,1],[0,2,3],[3,4,6],[6,8,9],[8,12],[1,2],[2,4],[4,9,10],[9,11,12],[10,11]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2,3],[0,1,2],[0,1,2,3,4],[0,2,3,4,5,6],[2,3,4,6,9,10],[3,5,6,7],[3,4,5,6,7,8,9],[5,6,7,8],[6,7,8,9,12],[4,6,8,9,10,11,12],[4,9,10,11],[9,10,11,12],[8,9,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,3,4,4,0,0,0,0,0,0,0,0,0],[3,0,8,0,0,0,0,0,0,0,0,0,0],[4,8,0,4,9,0,0,0,0,0,0,0,0],[4,0,4,0,5,0,5,0,0,0,0,0,0],[0,0,9,5,0,0,5,0,0,10,10,0,0],[0,0,0,0,0,0,1,1,0,0,0,0,0],[0,0,0,5,5,1,0,1,6,6,0,0,0],[0,0,0,0,0,1,1,0,2,0,0,0,0],[0,0,0,0,0,0,6,2,0,6,0,0,7],[0,0,0,0,10,0,6,0,6,0,10,11,11],[0,0,0,0,10,0,0,0,0,10,0,12,0],[0,0,0,0,0,0,0,0,0,11,12,0,11],[0,0,0,0,0,0,0,0,7,11,0,11,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([2,2,3,3,3,2,3,2,3,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,9),(1,11),(14,15),(16,17),(18,19),(20,21),(23,24)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,13),(13,3),(3,4),(4,1),(1,2),(2,0)],[(12,13),(13,3),(3,4),(4,1)],[(12,13),(13,3),(3,4),(4,1),(1,2)],[(12,13),(13,3)],[(12,13),(13,3),(3,4)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7)],[(12,13),(13,10),(10,11),(11,8)],[(12,13),(13,10),(10,11),(11,8),(8,9)],[(12,13),(13,10)],[(12,13),(13,10),(10,11)],[],[(12,13)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,17),(17,14)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5),(5,15)],[(12,13),(13,10),(10,11),(11,8),(8,19),(19,16)],[(12,13),(13,10),(10,11),(11,8),(8,9),(9,6),(6,17)],[(12,13),(13,10),(10,21),(21,18)],[(12,13),(13,10),(10,11),(11,8),(8,19)],[(12,22),(22,20)],[(12,13),(13,10),(10,21)],[(12,22)],[(12,22),(22,20),(20,25),(25,23)],[(12,13),(13,10),(10,21),(21,18),(18,24)],[(12,22),(22,20),(20,25)]]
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
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(387951930,14880348,373071582,2),(14880321,531441,14348880,2),(551150,19709,531441,2),(531440,(-27),531467,2)],[(387951930,14880348,373071582,26),(14880321,531441,14348880,24),(551150,19683,531467,22),(531440,(-27),531467,24)],[(387971613,14900031,373071582,2),(387951956,14880374,373071582,2),(387951930,14880348,373071582,126),(387951929,14880374,373071555,2),(373622732,551124,373071608,2),(373603022,(-14348881),387951903,2),(14900057,551124,14348933,2),(14900030,551124,14348906,2),(14900004,(-373051899),387951903,2),(14880321,531441,14348880,106),(551879,20438,531441,2),(551150,19709,531441,92),(531440,(-27),531467,108)],[(387971613,14368590,373603023,14),(387952659,14349636,373603023,2),(387951956,14348933,373603023,16),(387951930,14348907,373603023,284),(387951929,14348906,373603023,18),(387951201,14348178,373603023,2),(373622732,551124,373071608,14),(373603022,(-1),373603023,16),(14900057,551124,14348933,12),(14900030,551124,14348906,14),(14900004,551124,14348880,12),(14881050,532170,14348880,2),(14880321,531441,14348880,216),(14879592,530712,14348880,2),(551879,19709,532170,16),(551150,19709,531441,182),(532169,(-1),532170,2),(531440,(-1),531441,226),(530711,(-1),530712,2)],[(387972342,551124,387421218,2),(387971613,551124,387420489,32),(387952659,531441,387421218,10),(387951956,531467,387420489,40),(387951930,531441,387420489,300),(387951929,14348933,373602996,54),(387951201,530712,387420489,10),(373623461,26,373623435,2),(373622732,551124,373071608,32),(373603022,531414,373071608,40),(14900786,531467,14369319,2),(14900759,551826,14348933,2),(14900733,551124,14349609,2),(14900057,551124,14348933,24),(14900030,551124,14348906,34),(14900004,531414,14368590,24),(14881050,531414,14349636,8),(14880321,531441,14348880,202),(14879592,531414,14348178,8),(551879,755,551124,42),(551150,19709,531441,172),(532169,755,531414,10),(531440,(-1),531441,220),(530711,(-703),531414,10)],[(387972342,14349636,373622706,8),(387971613,14368590,373603023,26),(387952685,14881103,373071582,2),(387952659,531441,387421218,12),(387952658,14348880,373603778,2),(387951956,14880374,373071582,23),(387951956,14348907,373603049,13),(387951930,14348907,373603023,130),(387951929,14348906,373603023,62),(387951227,14879618,373071609,2),(387951201,14328495,373622706,12),(387951200,531467,387419733,2),(373623461,551124,373072337,8),(373622732,551123,373071609,26),(373603751,(-27),373603778,2),(373603022,26,373602996,36),(373602293,(-27),373602320,2),(14900786,20438,14880348,6),(14900759,20411,14880348,8),(14900733,531414,14369319,6),(14900057,19683,14880374,18),(14900030,19683,14880347,32),(14900004,(-27),14900031,18),(14881050,(-373070853),387951903,8),(14880321,531414,14348907,70),(14879592,530712,14348880,8),(551879,755,551124,40),(551150,19683,531467,70),(532169,702,531467,12),(531440,(-1),531441,86),(530711,(-373071583),373602294,12)],[(387972342,730,387971612,6),(387971613,531441,387440172,6),(387952685,14349662,373603023,2),(387952659,14880374,373072285,2),(387952658,14348906,373603752,4),(387951956,14348907,373603049,10),(387951930,14348907,373603023,16),(387951929,531467,387420462,20),(387951227,14348204,373603023,2),(387951201,14348152,373603049,2),(387951200,14880347,373070853,4),(373623461,551124,373072337,4),(373623461,551123,373072338,2),(373622732,531441,373091291,6),(373603751,755,373602996,2),(373603022,531441,373071581,10),(373602293,(-20412),373622705,2),(14900786,26,14900760,4),(14900759,551123,14349636,8),(14900733,702,14900031,4),(14900057,19709,14880348,4),(14900030,(-373051873),387951903,8),(14900004,551853,14348151,4),(14880321,(-373071582),387951903,4),(551879,(-373071556),373623435,10),(551150,(-373071556),373622706,10),(532169,26,532143,2),(531440,26,531414,10),(530711,(-373071609),373602320,2)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 217779 14 [(387972368,93238418237097731348227669380916638677745333770294024467555601468080),(387972342,(-279715468777397297272331497159552188323875565056169784812658258043360)),(387972341,40611018685554459351135449458212184953366409886842859877617039825327226562),(387972315,40610925447350287866034043675552051142478757576989265297088517775436924800),(387971639,93239060435901515444750235397224784192333079346817655410286236487120),(387971613,(-279717395375283073931006701935615809933601196289689801694378945035040)),(387971612,40611298402307632881579930850782871827474589860677589285736096217096260718),(387971586,40611205163461264067115412529615227002812596040299897990504273164329987200),(387952685,(-93238418237097731348227669380916638677745333770294024467555601468080)),(387952659,(-93239488567618248614843733661132807508408123267818862765783401292558)),(387952658,(-186476622408582832754010329514727526330055187364874552989605491769842)),(387952632,186477050540299565924103827778635549646130231285875760345102656575280),(387951956,(-466194874048282320723984606713757232803679609406801481572220782990240)),(387951930,(-745919547710422910514925983418758309762359041015922672440621491033764)),(387951929,(-932388677762112331129481005179266890629783675422085360973715208599676)),(387951903,40612417271032874020738108363755659778197536747890020154077961524764555040),(387951227,(-93238418237097731348227669380916638677745333770294024467555601468080)),(387951201,(-93239488567618248614843733661132807508408123267818862765783401292558)),(387951200,(-186476622408582832754010329514727526330055187364874552989605491769842)),(387951174,186477050540299565924103827778635549646130231285875760345102656575280),(387440927,40610832208932050768302695447882670225840079831655495003064050219835456720),(387440901,40611205162819065263331316007049210694667081452554321466873330433694968160),(387440900,40610738970727879283201289665222536414952427521801900422535528169945154958),(387440874,40610832208932050768302695447882670225840079831655495003064050219835456720),(387440198,40611111924400828165599967779379829778028403707220551172848862878093500080),(387440172,40611484880856639350189343536317162618622529641496187680305967543275022240),(387440171,40611018685554459351135449458212184953366409886842859877617039825327226562),(387440145,40611111924400828165599967779379829778028403707220551172848862878093500080),(387421244,40610925447350287866034043675552051142478757576989265297088517775436924800),(387421218,81223249476325788732416567344990988941980604095715695535218164251920920638),(387421217,40610832208932050768302695447882670225840079831655495003064050219835456720),(387421192,40610925447350287866034043675552051142478757576989265297088517775436924800),(387421191,40611298401023236748432721789709344505554733762407916047401852483585269922),(387420515,81222969759786680814602028397429549173623449557361141840595053365863052800),(387420489,203062832298687626714023456653999418172635183421042781515634483547341224004),(387420488,81222783280381409929578576744319994968578969753316791208898293803338105920),(387420463,81222969759786680814602028397429549173623449557361141840595053365863052800),(387420462,121836039704028539550373993910693228666523292213361527910249175947578164156),(387419786,40610925447350287866034043675552051142478757576989265297088517775436924800),(387419760,81223249476325788732416567344990988941980604095715695535218164251920920638),(387419759,40610832208932050768302695447882670225840079831655495003064050219835456720),(387419734,40610925447350287866034043675552051142478757576989265297088517775436924800),(387419733,40611298401023236748432721789709344505554733762407916047401852483585269922),(387400806,40611484880856639350189343536317162618622529641496187680305967543275022240),(387400780,40611111924400828165599967779379829778028403707220551172848862878093500080),(387400779,40611111924400828165599967779379829778028403707220551172848862878093500080),(387400077,40611205162819065263331316007049210694667081452554321466873330433694968160),(387400051,40610832208932050768302695447882670225840079831655495003064050219835456720),(387400050,40610832208932050768302695447882670225840079831655495003064050219835456720),(373623461,(-279715468777397297272331497159552188323875565056169784812658258043360)),(373623435,40611671355980581763978608964940165190550566046096240036049430925244605840),(373623434,40610925447350287866034043675552051142478757576989265297088517775436924800),(373623408,40610925447350287866034043675552051142478757576989265297088517775436924800),(373622732,(-279717395375283073931006701935615809933601196289689801694378945035040)),(373622706,40611951077229157241882349775791961834983471604208021112146864773797963760),(373622705,40611205163461264067115412529615227002812596040299897990504273164329987200),(373622679,40611205163461264067115412529615227002812596040299897990504273164329987200),(373603778,279715468777397297272331497159552188323875565056169784812658258043360),(373603752,466195302179999053894078104977665256119754653327802688927717947795678),(373603751,(-93238418237097731348227669380916638677745333770294024467555601468080)),(373603725,186477050540299565924103827778635549646130231285875760345102656575280),(373603049,1398585692481756653585334611227224953325373748815798884508932907542080),(373603023,40614561789545254594716345089407172450615689987554548718979221149331327444),(373603022,(-466194874048282320723984606713757232803679609406801481572220782990240)),(373602996,40612417271032874020738108363755659778197536747890020154077961524764555040),(373602320,279715468777397297272331497159552188323875565056169784812658258043360),(373602294,466195302179999053894078104977665256119754653327802688927717947795678),(373602293,(-93238418237097731348227669380916638677745333770294024467555601468080)),(373602267,186477050540299565924103827778635549646130231285875760345102656575280),(373092021,40610925447350287866034043675552051142478757576989265297088517775436924800),(373092020,40611205162819065263331316007049210694667081452554321466873330433694968160),(373091994,81223342714529960217517973127651122752868256405569290115746686301811222400),(373091993,40610832208932050768302695447882670225840079831655495003064050219835456720),(373091967,40610925447350287866034043675552051142478757576989265297088517775436924800),(373091292,40611205163461264067115412529615227002812596040299897990504273164329987200),(373091291,40611484880856639350189343536317162618622529641496187680305967543275022240),(373091265,81223902157027128866441579965748257581257199557157540353731140092886633600),(373091264,40611111924400828165599967779379829778028403707220551172848862878093500080),(373091238,40611205163461264067115412529615227002812596040299897990504273164329987200),(373072338,40611391640511804366681336633443005638362242170531183866264618266986562480),(373072337,40611298402093567268949988405773624721723564425197413572240150711385094400),(373072312,40610925447350287866034043675552051142478757576989265297088517775436924800),(373072311,121836972103195592860112049699522254472714643484058168047715815680064058000),(373072310,40610925447350287866034043675552051142478757576989265297088517775436924800),(373072285,40611298402093567268949988405773624721723564425197413572240150711385094400),(373072284,40611391640511804366681336633443005638362242170531183866264618266986562480),(373071609,121836319427417802608971222699431173912124155754907480035054105358234235040),(373071608,81223715679548455867194786987843479439834329478744423242051262251048678400),(373071583,81222969759786680814602028397429549173623449557361141840595053365863052800),(373071582,324906238025708273202263642550161151442997469535415401372822324643217707600),(373071581,81222969759786680814602028397429549173623449557361141840595053365863052800),(373071556,81223715679548455867194786987843479439834329478744423242051262251048678400),(373071555,121836319427417802608971222699431173912124155754907480035054105358234235040),(373070880,40611391640511804366681336633443005638362242170531183866264618266986562480),(373070879,40611298402093567268949988405773624721723564425197413572240150711385094400),(373070854,40610925447350287866034043675552051142478757576989265297088517775436924800),(373070853,121836972103195592860112049699522254472714643484058168047715815680064058000),(373070852,40610925447350287866034043675552051142478757576989265297088517775436924800),(373070827,40611298402093567268949988405773624721723564425197413572240150711385094400),(373070826,40611391640511804366681336633443005638362242170531183866264618266986562480),(373051926,40611205163461264067115412529615227002812596040299897990504273164329987200),(373051900,40611111924400828165599967779379829778028403707220551172848862878093500080),(373051899,81223902157027128866441579965748257581257199557157540353731140092886633600),(373051873,40611484880856639350189343536317162618622529641496187680305967543275022240),(373051872,40611205163461264067115412529615227002812596040299897990504273164329987200),(373051197,40610925447350287866034043675552051142478757576989265297088517775436924800),(373051171,40610832208932050768302695447882670225840079831655495003064050219835456720),(373051170,81223342714529960217517973127651122752868256405569290115746686301811222400),(373051144,40611205162819065263331316007049210694667081452554321466873330433694968160),(373051143,40610925447350287866034043675552051142478757576989265297088517775436924800),(14900786,(-186477050540299565924103827778635549646130231285875760345102656575280)),(14900760,559431579753598378641185560335412522162338875688863200568047151105760),(14900759,(-372953672948882398678114157293363075976185418650750313334708148345122)),(14900733,(-186477050540299565924103827778635549646130231285875760345102656575280)),(14900057,(-186478334939381558486256466538391025741268116942872146284092708547920)),(14900031,559435432953793208450989710196441145134295791180249496307516759428640),(14900030,(-372956241744097538449327869580440471927421573980985033517431711308558)),(14900004,(-186478334939381558486256466538391025741268116942872146284092708547920)),(14881103,186477050540299565924103827778635549646130231285875760345102656575280),(14881077,186479191203797972525224041801804922281291342695109273172329054733278),(14881076,186477050540299565924103827778635549646130231285875760345102656575280),(14881050,(-856264416414038967575263413896540023225752237126888236346185358)),(14880374,932390818433474332861350004513467720521694139408997402936712124551840),(14880348,1491840807977692793364048975568787053055674306926844681188545645131524),(14880347,932390818433474332861350004513467720521694139408997402936712124551840),(14880321,(-186483900689051174467180277478375707271461291586436340669584496031444)),(14879645,186477050540299565924103827778635549646130231285875760345102656575280),(14879619,186479191203797972525224041801804922281291342695109273172329054733278),(14879618,186477050540299565924103827778635549646130231285875760345102656575280),(14879592,(-856264416414038967575263413896540023225752237126888236346185358)),(14369345,40611111924400828165599967779379829778028403707220551172848862878093500080),(14369319,40611484880856639350189343536317162618622529641496187680305967543275022240),(14369318,40611018685554459351135449458212184953366409886842859877617039825327226562),(14369292,40611111924400828165599967779379829778028403707220551172848862878093500080),(14368616,40611391641796203448673898786081765393838337308416840862650557257038535120),(14368590,40611764600820829015940154957183432145722719591433975499545072467510763360),(14368589,40611298402307632881579930850782871827474589860677589285736096217096260718),(14368563,40611391641796203448673898786081765393838337308416840862650557257038535120),(14349662,40611391640511804366681336633443005638362242170531183866264618266986562480),(14349636,81224181877419439927931281809024790811793565092043569192701685705093806162),(14349635,40611298401023236748432721789709344505554733762407916047401852483585269922),(14349610,40611391640511804366681336633443005638362242170531183866264618266986562480),(14349609,40611764597609812880633824928887849492730709615330917088425023935044056396),(14348933,81224461590533480350596879826513369057400971621664462736948589860724731040),(14348907,203066841663699637554022931297729025234943259146066275099280837039781274396),(14348906,81224275107703122802887378042878906495712438696300284060158395746045098556),(14348881,81224461590533480350596879826513369057400971621664462736948589860724731040),(14348880,121837997749557668240101806277173119801737606071476158926166163008819047768),(14348204,40611391640511804366681336633443005638362242170531183866264618266986562480),(14348178,81224181877419439927931281809024790811793565092043569192701685705093806162),(14348177,40611298401023236748432721789709344505554733762407916047401852483585269922),(14348152,40611391640511804366681336633443005638362242170531183866264618266986562480),(14348151,40611764597609812880633824928887849492730709615330917088425023935044056396),(14329224,40611764600820829015940154957183432145722719591433975499545072467510763360),(14329198,40611391641796203448673898786081765393838337308416840862650557257038535120),(14329197,40611391641796203448673898786081765393838337308416840862650557257038535120),(14328495,40611484880856639350189343536317162618622529641496187680305967543275022240),(14328469,40611111924400828165599967779379829778028403707220551172848862878093500080),(14328468,40611111924400828165599967779379829778028403707220551172848862878093500080),(551879,(-466195302179999053894078104977665256119754653327802688927717947795678)),(551853,40612696988000114638233516185394099052427915234426405084620605150003802798),(551852,40611391640511804366681336633443005638362242170531183866264618266986562480),(551826,40611391640511804366681336633443005638362242170531183866264618266986562480),(551150,(-466198513196134360224106400560318248129730756386213808976250414502642)),(551124,40612976716312941832546268890523434484690692684241671226616256358289628322),(551123,40611671359833781958808418769090026219173538003011731422345170394852928720),(551097,40611671359833781958808418769090026219173538003011731422345170394852928720),(532196,466195302179999053894078104977665256119754653327802688927717947795678),(532170,652679416936628755958014378199982420747817903163475865060822679400802),(532169,(-93239488567618248614843733661132807508408123267818862765783401292558)),(532143,186479191203797972525224041801804922281291342695109273172329054733278),(531467,2330990425309801306525217544165024910418707777506267576369730610630884),(531441,40616519861833033089445416298833315649248329240434361147382529368756619038),(531440,(-466200225732830783432790336398177498466526560468366591888493624667524)),(531414,40612883481319782059474700682418574425415297844838110710945806812631694004),(530738,466195302179999053894078104977665256119754653327802688927717947795678),(530712,652679416936628755958014378199982420747817903163475865060822679400802),(530711,(-93239488567618248614843733661132807508408123267818862765783401292558)),(530685,186479191203797972525224041801804922281291342695109273172329054733278),(20439,81222969759786680814602028397429549173623449557361141840595053365863052800),(20438,121835946465182170735909475589525583841861298392983836615017352894811890638),(20412,203062925537533995528487974975167062997297177241420472810866306600107497522),(20411,81222783280381409929578576744319994968578969753316791208898293803338105920),(20385,81222969759786680814602028397429549173623449557361141840595053365863052800),(19710,81223529199715046876264018476508855589680449927525053739545653148600179200),(19709,121836785635349975147500509811592234391946065468305911915508095672256190082),(19683,203064324175245131828215709203734461288049542372649877470698558306539212158),(19682,81223342719025360690556248561873727228821808912624861974797422030836498880),(19656,81223529199715046876264018476508855589680449927525053739545653148600179200),(756,81224181877419439927931281809024790811793565092043569192701685705093806162),(755,121836972103195592860112049699522254472714643484058168047715815680064058000),(730,81223249476325788732416567344990988941980604095715695535218164251920920638),(729,324908289326138920189865902433582146912264680310511153310701620246455924804),(728,81223249476325788732416567344990988941980604095715695535218164251920920638),(703,121836972103195592860112049699522254472714643484058168047715815680064058000),(702,81224181877419439927931281809024790811793565092043569192701685705093806162),(27,243677673869420679559141142262621654142727320546887719795538510011925345516),(26,243679538663473467045478168786950711049897044786300368285012006483778695360),(1,162449575871615410430541989357101276118046807839678216769190166850946480164),(0,446763257154762494200646400418925906004408526922761040268960008806953126554)]
def codeData:List (List ℤ):=[[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,729,0,0,0,0,0,0,0,0,0,0],[0,(-729),0,0,19683,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,(-19683),0,0,0,0,0,0,531441,531441,0,0],[0,0,0,(-1),0,0,(-27),0,0,0,0,0,0],[0,0,0,0,0,27,0,27,0,0,0,0,0],[0,0,0,0,0,0,(-27),0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,(-531441),0,0,0,0,0,0,14348907,14348907],[0,0,0,0,(-531441),0,0,0,0,0,0,387420489,0],[0,0,0,0,0,0,0,0,0,(-14348907),(-387420489),0,0],[0,0,0,0,0,0,0,0,0,(-14348907),0,0,0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2,3]),8191),((1,[0,1,2]),8191),((2,[0,1,2,3,4]),8191),((3,[0,2,3,4,5,6]),8189),((4,[2,3,4,6,9,10]),8188),((5,[3,5,6,7]),8184),((6,[3,4,5,6,7,8,9]),8184),((7,[5,6,7,8]),8176),((8,[6,7,8,9,12]),8144),((9,[4,6,8,9,10,11,12]),8016),((10,[4,9,10,11]),7952),((11,[9,10,11,12]),7936),((12,[8,9,11,12]),6912)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187),(8,8183)],[(3,8188),(5,8186),(6,8185),(9,8182),(10,8181),(12,8179)],[(7,8184),(11,8180),(13,8178),(14,8177),(19,8172),(21,8170),(22,8169),(25,8166),(26,8165),(28,8163)],[(15,8176),(23,8168),(27,8164),(30,8161),(39,8152),(43,8148),(46,8145),(51,8140),(54,8137),(58,8133),(71,8120),(75,8116),(78,8113),(83,8108),(86,8105),(90,8101)],[(31,8160),(47,8144),(55,8136),(59,8132),(79,8112),(87,8104),(91,8100),(103,8088),(107,8084),(115,8076),(527,7664),(535,7656),(539,7652),(551,7640),(555,7636),(563,7628),(583,7608),(587,7604),(595,7596),(1039,7152),(1047,7144),(1051,7140),(1063,7128),(1067,7124),(1075,7116),(1095,7096),(1099,7092),(1107,7084)],[(63,8128),(95,8096),(111,8080),(119,8072),(159,8032),(175,8016),(183,8008),(207,7984),(215,7976),(231,7960),(543,7648),(559,7632),(567,7624),(591,7600),(599,7592),(615,7576),(655,7536),(663,7528),(679,7512),(711,7480),(1055,7136),(1071,7120),(1079,7112),(1103,7088),(1111,7080),(1127,7064),(1167,7024),(1175,7016),(1191,7000),(1223,6968)],[(127,8064),(191,8000),(223,7968),(239,7952),(247,7944),(319,7872),(351,7840),(367,7824),(375,7816),(415,7776),(431,7760),(439,7752),(463,7728),(471,7720),(487,7704),(575,7616),(607,7584),(623,7568),(631,7560),(671,7520),(687,7504),(695,7496),(719,7472),(727,7464),(743,7448),(799,7392),(815,7376),(823,7368),(847,7344),(855,7336),(871,7320),(911,7280),(919,7272),(935,7256),(967,7224),(1087,7104),(1119,7072),(1135,7056),(1143,7048),(1183,7008),(1199,6992),(1207,6984),(1231,6960),(1239,6952),(1255,6936),(1311,6880),(1327,6864),(1335,6856),(1359,6832),(1367,6824),(1383,6808),(1423,6768),(1431,6760),(1447,6744),(1479,6712),(1567,6624),(1583,6608),(1591,6600),(1615,6576),(1623,6568),(1639,6552),(1679,6512),(1687,6504),(1703,6488),(1735,6456)],[(255,7936),(383,7808),(447,7744),(479,7712),(495,7696),(639,7552),(703,7488),(735,7456),(751,7440),(831,7360),(863,7328),(879,7312),(927,7264),(943,7248),(975,7216),(1151,7040),(1215,6976),(1247,6944),(1263,6928),(1343,6848),(1375,6816),(1391,6800),(1439,6752),(1455,6736),(1487,6704),(1599,6592),(1631,6560),(1647,6544),(1695,6496),(1711,6480),(1743,6448),(1823,6368),(1839,6352),(1871,6320),(1935,6256)],[(511,7680),(767,7424),(895,7296),(959,7232),(1007,7184),(1279,6912),(1407,6784),(1471,6720),(1519,6672),(1663,6528),(1727,6464),(1775,6416),(1855,6336),(1903,6288),(1967,6224),(4351,3840),(4479,3712),(4543,3648),(4591,3600),(4735,3456),(4799,3392),(4847,3344),(4927,3264),(4975,3216),(5039,3152),(5247,2944),(5311,2880),(5359,2832),(5439,2752),(5487,2704),(5551,2640),(5695,2496),(5743,2448),(5807,2384),(5935,2256)],[(1023,7168),(1535,6656),(1791,6400),(1983,6208),(2031,6160),(2559,5632),(2815,5376),(3007,5184),(3055,5136),(3327,4864),(3519,4672),(3567,4624),(3775,4416),(3823,4368),(4015,4176),(4607,3584),(4863,3328),(5055,3136),(5103,3088),(5375,2816),(5567,2624),(5615,2576),(5823,2368),(5871,2320),(6063,2128),(6399,1792),(6591,1600),(6639,1552),(6847,1344),(6895,1296),(7087,1104),(7359,832),(7407,784),(7599,592),(7855,336)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(4079,4112),(5119,3072),(5631,2560),(5887,2304),(6127,2064),(6655,1536),(6911,1280),(7151,1040),(7423,768),(7663,528),(7919,272)],[(4095,4096),(6143,2048),(7167,1024),(7679,512),(7935,256)],[(8191,0)]]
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
end SevenPatch60
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch61
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-3)),(2,(-2))}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),(0,(-3),false),(0,(-2),false),(0,(-2),true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,true),(1,(-4),false),(1,(-3),false),(1,(-3),true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,true),(2,(-4),false),(2,(-4),true),(2,(-3),false),(2,(-3),true),(2,(-2),true)]
def lidx:Fin 13→Fin 26:=![2,4,7,9,11,12,15,17,19,20,22,24,25]
def ridx:Fin 13→Fin 26:=![10,3,1,18,8,0,16,6,23,14,21,13,5]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[2,5],[1,2],[7,12],[4,5,7],[0,2,4],[0,1],[9,11,12],[6,7,9],[3,4,6],[0,3],[10,11],[8,9,10],[6,8]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2,3,4],[0,1,2],[0,1,2,4,5],[0,3,4,6],[0,2,3,4,5,6,7],[2,4,5,7],[3,4,6,7,8,9],[4,5,6,7,9,12],[6,8,9,10],[6,7,8,9,10,11,12],[8,9,10,11],[9,10,11,12],[7,9,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,5,4,9,4,0,0,0,0,0,0,0,0],[5,0,1,0,0,0,0,0,0,0,0,0,0],[4,1,0,0,4,0,0,0,0,0,0,0,0],[9,0,0,0,8,0,8,0,0,0,0,0,0],[4,0,4,8,0,3,8,3,0,0,0,0,0],[0,0,0,0,3,0,0,3,0,0,0,0,0],[0,0,0,8,8,0,0,7,12,7,0,0,0],[0,0,0,0,3,3,7,0,0,7,0,0,2],[0,0,0,0,0,0,12,0,0,11,11,0,0],[0,0,0,0,0,0,7,7,11,0,11,6,6],[0,0,0,0,0,0,0,0,11,11,0,10,0],[0,0,0,0,0,0,0,0,0,6,10,0,6],[0,0,0,0,0,0,0,2,0,6,0,6,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([3,2,3,2,3,2,3,3,2,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,9),(1,11),(14,15),(16,17),(18,19),(21,22),(23,24)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,3),(3,4),(4,1),(1,2),(2,0)],[(12,3),(3,4),(4,1)],[(12,3),(3,4),(4,1),(1,2)],[(12,3)],[(12,3),(3,4)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5)],[(12,10),(10,11),(11,8),(8,9),(9,6)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,7)],[(12,10),(10,11),(11,8)],[(12,10),(10,11),(11,8),(8,9)],[(12,10)],[(12,10),(10,11)],[],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5),(5,15),(15,13)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,17),(17,14)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5),(5,15)],[(12,10),(10,11),(11,8),(8,19),(19,16)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,17)],[(12,10),(10,20),(20,18)],[(12,10),(10,11),(11,8),(8,19)],[(12,10),(10,20)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,17),(17,14),(14,24),(24,21)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5),(5,15),(15,13),(13,22)],[(12,10),(10,11),(11,8),(8,19),(19,16),(16,25),(25,23)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,17),(17,14),(14,24)],[(12,10),(10,11),(11,8),(8,19),(19,16),(16,25)]]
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
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(401749713,14348907,387400806,2),(387421218,20412,387400806,2),(551150,19709,531441,2),(531440,(-27),531467,2)],[(401749713,14348907,387400806,30),(387421218,20412,387400806,24),(551150,19709,531441,24),(531440,(-27),531467,30)],[(401749713,14348907,387400806,168),(387952659,(-13816737),401769396,2),(387951956,551124,387400832,2),(387421244,(-14348152),401769396,2),(387421218,20412,387400806,106),(551879,20438,531441,2),(551150,19709,531441,106),(531440,(-27),531467,168)],[(402281154,14879619,387401535,2),(401749740,14348907,387400833,2),(401749739,14348907,387400832,2),(401749713,14348907,387400806,440),(401749687,14348907,387400780,2),(401749686,14348907,387400779,2),(401218272,14348907,386869365,2),(387952659,551124,387401535,14),(387951956,551124,387400832,14),(387932246,531467,387400779,2),(387421245,20412,387400833,2),(387421244,20412,387400832,14),(387421218,20412,387400806,216),(387421191,20412,387400779,2),(386869366,(-531467),387400833,2),(14899328,551124,14348204,2),(14879618,531467,14348151,2),(13816738,(-531467),14348205,2),(13797028,(-551124),14348152,2),(551879,20412,531467,14),(551150,19709,531441,216),(532169,755,531414,2),(531440,(-27),531467,440),(530711,(-756),531467,2)],[(402300863,755,402300108,2),(402300134,531467,401768667,2),(402281154,14348907,387932247,12),(401749740,14348907,387400833,12),(401749739,755,401748984,12),(401749713,14348907,387400806,546),(401749687,703,401748984,12),(401749686,14348907,387400779,12),(401218272,13816737,387401535,12),(387952659,20412,387932247,32),(387952658,755,387951903,2),(387952632,551097,387401535,2),(387951956,19709,387932247,32),(387932246,(-1),387932247,12),(387421245,20412,387400833,8),(387421244,755,387420489,32),(387421218,20412,387400806,206),(387421217,19682,387401535,2),(387421191,20412,387400779,8),(386869366,(-531467),387400833,12),(14900057,531467,14368590,2),(14899328,551124,14348204,8),(14879618,531414,14348204,12),(13816738,(-531414),14348152,12),(13797028,(-551124),14348152,8),(551879,755,551124,32),(551150,19709,531441,206),(532169,755,531414,12),(531440,26,531414,546),(530711,(-703),531414,12)],[(402300863,26,402300837,6),(402300134,14348204,387951930,6),(402281180,14348178,387933002,2),(402281154,14879645,387401509,20),(402281127,14348880,387932247,2),(402280424,26,402280398,2),(401749740,(-19656),401769396,20),(401749739,729,401749010,20),(401749714,(-19709),401769423,2),(401749713,14348907,387400806,282),(401749712,14348907,387400805,2),(401749687,14348880,387400807,20),(401749686,14879592,386870094,5),(401749686,14348881,387400805,15),(401218299,729,401217570,2),(401218272,13816737,387401535,20),(401218246,13816737,387401509,2),(401217544,(-26),401217570,2),(387952659,551853,387400806,26),(387952658,551852,387400806,5),(387952658,20438,387932220,1),(387952632,20385,387932247,6),(387951956,551123,387400833,26),(387932975,728,387932247,2),(387932246,530685,387401561,20),(387421245,756,387420489,10),(387421244,(-14348152),401769396,26),(387421218,20412,387400806,80),(387421217,551852,386869365,6),(387421191,(-530738),387951929,10),(386870095,(-530738),387400833,2),(386869366,1,386869365,20),(14900057,(-387400780),402300837,5),(14900057,531467,14368590,1),(14899328,(-386869339),401768667,10),(14880347,702,14879645,2),(14879618,26,14879592,20),(13817467,(-531441),14348908,2),(13816738,(-532143),14348881,20),(13797028,(-20438),13817466,10),(551879,755,551124,6),(551879,26,551853,20),(551150,19683,531467,80),(532169,728,531441,20),(531440,26,531414,282),(530711,(-703),531414,20)],[(402300863,14899302,387401561,4),(402300134,19683,402280451,4),(402281180,14879645,387401535,4),(402281154,14879619,387401535,8),(402281127,14880321,387400806,4),(402280424,14348177,387932247,4),(401749740,(-530685),402280425,8),(401749739,728,401749011,8),(401749714,756,401748958,4),(401749713,14348907,387400806,40),(401749712,14348906,387400806,4),(401749687,14348907,387400780,8),(401749686,729,401748957,8),(401218299,13816764,387401535,4),(401218272,14348907,386869365,8),(401218246,729,401217517,4),(401217544,13816737,387400807,4),(387952659,532170,387420489,4),(387952658,20385,387932273,4),(387952632,20385,387932247,4),(387951956,(-13817440),401769396,4),(387932975,728,387932247,4),(387932246,530738,387401508,8),(387421245,(-14348151),401769396,4),(387421244,551123,386870121,4),(387421218,729,387420489,8),(387421217,19656,387401561,4),(387421191,729,387420462,4),(386870095,(-531441),387401536,4),(386869366,(-532143),387401509,8),(14900057,20438,14879619,4),(14899328,(-703),14900031,4),(14880347,702,14879645,4),(14879618,531441,14348177,8),(13817467,(-26),13817493,4),(13816738,(-387932220),401748958,4),(13816738,(-551123),14367861,4),(13797028,(-387420515),401217543,4),(551879,26,551853,4),(551150,(-13816711),14367861,8),(532169,(-27),532196,8),(531440,(-27),531467,40),(530711,(-14348881),14879592,8)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 218338 14 [(402300863,(-192302663405084037971467748480769635867425249106767776603083567227620)),(402300837,41987603906690729670060713149671621313974746334104841223589447050651776396),(402300836,41987123149481745388966514147366435126013257617190392256586852975621876264),(402300810,41987123149481745388966514147366435126013257617190392256586852975621876264),(402300134,(-192302663405084037971467748480769635867425249106767776603083567227620)),(402300108,41987603906690729670060713149671621313974746334104841223589447050651776396),(402300107,41987123149481745388966514147366435126013257617190392256586852975621876264),(402300081,41987123149481745388966514147366435126013257617190392256586852975621876264),(402281180,(-192302223028734862872108560548818677106883459904543009686095298792830)),(402281154,(-384606207563874897733185140465339631241563639296553461891044719441090)),(402281153,96151001420406196465817164720848330247153275152413540703030310459042),(402281127,(-192302223028734862872108560548818677106883459904543009686095298792830)),(402280451,384604886433818900843576309029588312974308709011310786289178866020450),(402280425,41988373119986614152095053785675695507700642078126618971097811020727936746),(402280424,(-192302223028734862872108560548818677106883459904543009686095298792830)),(402280398,41987507754368179207867357723675464714326231925899403567373142154487896714),(401769423,41987219300923542144338079323719087925302265312254746894894472994200770096),(401769422,41987603906690729670060713149671621313974746334104841223589447050651776396),(401769396,83975880878978762926690468521781493330533524624140641571148089805313778676),(401769395,41987123149481745388966514147366435126013257617190392256586852975621876264),(401769369,41987219300923542144338079323719087925302265312254746894894472994200770096),(401768694,41987219300923542144338079323719087925302265312254746894894472994200770096),(401768693,41987603906690729670060713149671621313974746334104841223589447050651776396),(401768667,83975880878978762926690468521781493330533524624140641571148089805313778676),(401768666,41987123149481745388966514147366435126013257617190392256586852975621876264),(401768640,41987219300923542144338079323719087925302265312254746894894472994200770096),(401749740,(-384606207563874897733185140465339631241563639296553461891044719441090)),(401749739,(-384606207563874897733185140465339631241563639296553461891044719441090)),(401749714,(-192302223028734862872108560548818677106883459904543009686095298792830)),(401749713,(-1923051075042848659585719688660770670542644517604540030465791599210436)),(401749712,(-192302223028734862872108560548818677106883459904543009686095298792830)),(401749687,(-384606207563874897733185140465339631241563639296553461891044719441090)),(401749686,(-384606207563874897733185140465339631241563639296553461891044719441090)),(401749011,41988180817323209068057082317927214738064774652877512203321207937160709126),(401749010,769213295884482034340636004074193725895744021777747508363970076160350),(401748985,384604886433818900843576309029588312974308709011310786289178866020450),(401748984,125968869327622755220662098946734963944486357003148831299020583753834839492),(401748983,384604886433818900843576309029588312974308709011310786289178866020450),(401748958,769213295884482034340636004074193725895744021777747508363970076160350),(401748957,41988180817323209068057082317927214738064774652877512203321207937160709126),(401218299,(-192302223028734862872108560548818677106883459904543009686095298792830)),(401218273,96151001420406196465817164720848330247153275152413540703030310459042),(401218272,(-384606207563874897733185140465339631241563639296553461891044719441090)),(401218246,(-192302223028734862872108560548818677106883459904543009686095298792830)),(401217570,41987507754368179207867357723675464714326231925899403567373142154487896714),(401217544,(-192302223028734862872108560548818677106883459904543009686095298792830)),(401217543,41988373119986614152095053785675695507700642078126618971097811020727936746),(401217517,384604886433818900843576309029588312974308709011310786289178866020450),(387952685,880753706821790249643503800359506713141083017908684877584985850),(387952659,(-192304865291872273735342303060035417547296922576651036786830057926430)),(387952658,(-192302663405084037971467748480769635867425249106767776603083567227620)),(387952632,(-192302663405084037971467748480769635867425249106767776603083567227620)),(387951956,(-192304865291872273735342303060035417547296922576651036786830057926430)),(387951930,41988084669404437224704759414050644410802392384274992241177862633364607594),(387951929,41987603906690729670060713149671621313974746334104841223589447050651776396),(387951903,41987603906690729670060713149671621313974746334104841223589447050651776396),(387933002,384604886433818900843576309029588312974308709011310786289178866020450),(387932976,769213295884482034340636004074193725895744021777747508363970076160350),(387932975,(-192302223028734862872108560548818677106883459904543009686095298792830)),(387932949,384604886433818900843576309029588312974308709011310786289178866020450),(387932273,769213295884482034340636004074193725895744021777747508363970076160350),(387932247,41989623103042272148403578219136633841798566904341535499132817407801165644),(387932246,(-384606207563874897733185140465339631241563639296553461891044719441090)),(387932220,41988373119986614152095053785675695507700642078126618971097811020727936746),(387421245,(-192303103782441684662358204052619036613596600987560918370972883778680)),(387421244,(-192304865291872273735342303060035417547296922576651036786830057926430)),(387421218,(-384612813250459935687342950734718112958150270980468957303887682951330)),(387421217,(-192302663405084037971467748480769635867425249106767776603083567227620)),(387421191,(-192303103782441684662358204052619036613596600987560918370972883778680)),(387420516,41987700059233471080141093065978524749743779222821980218409928984545823144),(387420515,41988084669404437224704759414050644410802392384274992241177862633364607594),(387420489,83976842412112853648665884927663325213666533916717388888061454340009101014),(387420488,41987603906690729670060713149671621313974746334104841223589447050651776396),(387420462,41987700059233471080141093065978524749743779222821980218409928984545823144),(387401562,769213295884482034340636004074193725895744021777747508363970076160350),(387401561,769213295884482034340636004074193725895744021777747508363970076160350),(387401536,384604886433818900843576309029588312974308709011310786289178866020450),(387401535,3846106553915244199013197898424527440125702298661282958130268876374140),(387401534,384604886433818900843576309029588312974308709011310786289178866020450),(387401509,769213295884482034340636004074193725895744021777747508363970076160350),(387401508,769213295884482034340636004074193725895744021777747508363970076160350),(387400833,41989430798176980276129842876833573806381019607418958848096030577743239214),(387400832,1538433637834923698818805085989430996174520066543257954954774436558050),(387400807,769213295884482034340636004074193725895744021777747508363970076160350),(387400806,125974157782870421287813726845053017543989226783762557844067059555546117248),(387400805,769213295884482034340636004074193725895744021777747508363970076160350),(387400780,1538433637834923698818805085989430996174520066543257954954774436558050),(387400779,41989430798176980276129842876833573806381019607418958848096030577743239214),(386870121,384604886433818900843576309029588312974308709011310786289178866020450),(386870095,(-192302223028734862872108560548818677106883459904543009686095298792830)),(386870094,769213295884482034340636004074193725895744021777747508363970076160350),(386870068,384604886433818900843576309029588312974308709011310786289178866020450),(386869392,41988373119986614152095053785675695507700642078126618971097811020727936746),(386869366,(-384606207563874897733185140465339631241563639296553461891044719441090)),(386869365,41989623103042272148403578219136633841798566904341535499132817407801165644),(386869339,769213295884482034340636004074193725895744021777747508363970076160350),(14900057,(-192302663405084037971467748480769635867425249106767776603083567227620)),(14900031,41987603906690729670060713149671621313974746334104841223589447050651776396),(14900030,41987123149481745388966514147366435126013257617190392256586852975621876264),(14900004,41987123149481745388966514147366435126013257617190392256586852975621876264),(14899328,(-192303103782441684662358204052619036613596600987560918370972883778680)),(14899302,41987700059233471080141093065978524749743779222821980218409928984545823144),(14899301,41987219300923542144338079323719087925302265312254746894894472994200770096),(14899275,41987219300923542144338079323719087925302265312254746894894472994200770096),(14880374,384604886433818900843576309029588312974308709011310786289178866020450),(14880348,769213295884482034340636004074193725895744021777747508363970076160350),(14880347,(-192302223028734862872108560548818677106883459904543009686095298792830)),(14880321,384604886433818900843576309029588312974308709011310786289178866020450),(14879645,769213295884482034340636004074193725895744021777747508363970076160350),(14879619,41989430798176980276129842876833573806381019607418958848096030577743239214),(14879618,(-384606207563874897733185140465339631241563639296553461891044719441090)),(14879592,41988180817323209068057082317927214738064774652877512203321207937160709126),(14368617,41987219300923542144338079323719087925302265312254746894894472994200770096),(14368616,41987603906690729670060713149671621313974746334104841223589447050651776396),(14368590,83975880878978762926690468521781493330533524624140641571148089805313778676),(14368589,41987123149481745388966514147366435126013257617190392256586852975621876264),(14368563,41987219300923542144338079323719087925302265312254746894894472994200770096),(14367888,41987315452585527830651176505570487745049871213791379817505223948505654944),(14367887,41987700059233471080141093065978524749743779222821980218409928984545823144),(14367861,83976073185605580869387076519153742799805619407068581766398975810507103064),(14367860,41987219300923542144338079323719087925302265312254746894894472994200770096),(14367834,41987315452585527830651176505570487745049871213791379817505223948505654944),(14348934,41988180817323209068057082317927214738064774652877512203321207937160709126),(14348933,41988373119986614152095053785675695507700642078126618971097811020727936746),(14348908,41987507754368179207867357723675464714326231925899403567373142154487896714),(14348907,125968869327622755220662098946734963944486357003148831299020583753834839492),(14348906,41987507754368179207867357723675464714326231925899403567373142154487896714),(14348881,41988373119986614152095053785675695507700642078126618971097811020727936746),(14348880,41988180817323209068057082317927214738064774652877512203321207937160709126),(14348205,83977034706629224419149133783614630277559472038101367089356485584955543890),(14348204,41989430798176980276129842876833573806381019607418958848096030577743239214),(14348179,41988180817323209068057082317927214738064774652877512203321207937160709126),(14348178,251940142536633019505931424515915845811094776309398161305333130617326652420),(14348177,41988180817323209068057082317927214738064774652877512203321207937160709126),(14348152,41989430798176980276129842876833573806381019607418958848096030577743239214),(14348151,83977034706629224419149133783614630277559472038101367089356485584955543890),(14328522,41987315452585527830651176505570487745049871213791379817505223948505654944),(14328496,41987219300923542144338079323719087925302265312254746894894472994200770096),(14328495,83976073185605580869387076519153742799805619407068581766398975810507103064),(14328469,41987700059233471080141093065978524749743779222821980218409928984545823144),(14328468,41987315452585527830651176505570487745049871213791379817505223948505654944),(13817493,384604886433818900843576309029588312974308709011310786289178866020450),(13817467,(-192302223028734862872108560548818677106883459904543009686095298792830)),(13817466,769213295884482034340636004074193725895744021777747508363970076160350),(13817440,384604886433818900843576309029588312974308709011310786289178866020450),(13816764,41988180817323209068057082317927214738064774652877512203321207937160709126),(13816738,(-384606207563874897733185140465339631241563639296553461891044719441090)),(13816737,41989430798176980276129842876833573806381019607418958848096030577743239214),(13816711,769213295884482034340636004074193725895744021777747508363970076160350),(13797081,41987219300923542144338079323719087925302265312254746894894472994200770096),(13797055,41987219300923542144338079323719087925302265312254746894894472994200770096),(13797054,41987700059233471080141093065978524749743779222821980218409928984545823144),(13797028,(-192303103782441684662358204052619036613596600987560918370972883778680)),(551879,(-192304865291872273735342303060035417547296922576651036786830057926430)),(551853,41988084669404437224704759414050644410802392384274992241177862633364607594),(551852,41987603906690729670060713149671621313974746334104841223589447050651776396),(551826,41987603906690729670060713149671621313974746334104841223589447050651776396),(551150,(-384612813250459935687342950734718112958150270980468957303887682951330)),(551124,83976842412112853648665884927663325213666533916717388888061454340009101014),(551123,83975880878978762926690468521781493330533524624140641571148089805313778676),(551097,83975880878978762926690468521781493330533524624140641571148089805313778676),(532196,769213295884482034340636004074193725895744021777747508363970076160350),(532170,1538433637834923698818805085989430996174520066543257954954774436558050),(532169,(-384606207563874897733185140465339631241563639296553461891044719441090)),(532143,769213295884482034340636004074193725895744021777747508363970076160350),(531467,3846106553915244199013197898424527440125702298661282958130268876374140),(531441,125974157782870421287813726845053017543989226783762557844067059555546117248),(531440,(-1923051075042848659585719688660770670542644517604540030465791599210436)),(531414,125968869327622755220662098946734963944486357003148831299020583753834839492),(530738,769213295884482034340636004074193725895744021777747508363970076160350),(530712,1538433637834923698818805085989430996174520066543257954954774436558050),(530711,(-384606207563874897733185140465339631241563639296553461891044719441090)),(530685,769213295884482034340636004074193725895744021777747508363970076160350),(20439,41987700059233471080141093065978524749743779222821980218409928984545823144),(20438,41988084669404437224704759414050644410802392384274992241177862633364607594),(20412,83976842412112853648665884927663325213666533916717388888061454340009101014),(20411,41987603906690729670060713149671621313974746334104841223589447050651776396),(20385,41987700059233471080141093065978524749743779222821980218409928984545823144),(19710,83976073185605580869387076519153742799805619407068581766398975810507103064),(19709,83976842412112853648665884927663325213666533916717388888061454340009101014),(19683,167955030981623099795933005825449092460446742498336836659197357133909805034),(19682,83975880878978762926690468521781493330533524624140641571148089805313778676),(19656,83976073185605580869387076519153742799805619407068581766398975810507103064),(756,41989430798176980276129842876833573806381019607418958848096030577743239214),(755,41989623103042272148403578219136633841798566904341535499132817407801165644),(730,41988373119986614152095053785675695507700642078126618971097811020727936746),(729,125974157782870421287813726845053017543989226783762557844067059555546117248),(728,41988373119986614152095053785675695507700642078126618971097811020727936746),(703,41989623103042272148403578219136633841798566904341535499132817407801165644),(702,41989430798176980276129842876833573806381019607418958848096030577743239214),(27,251940142536633019505931424515915845811094776309398161305333130617326652420),(26,125974157782870421287813726845053017543989226783762557844067059555546117248),(1,125968869327622755220662098946734963944486357003148831299020583753834839492),(0,377927617879901748492000398363290965268553871140710298888552185803425948464)]
def codeData:List (List ℤ):=[[0,0,27,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[(-27),0,0,0,(-27),0,0,0,0,0,0,0,0],[0,0,0,0,(-531441),0,(-531441),0,0,0,0,0,0],[0,0,27,531441,0,1,0,0,0,0,0,0,0],[0,0,0,0,(-1),0,0,(-1),0,0,0,0,0],[0,0,0,531441,0,0,0,(-19683),0,(-19683),0,0,0],[0,0,0,0,0,1,19683,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,(-387420489),(-387420489),0,0],[0,0,0,0,0,0,19683,0,387420489,0,0,(-729),(-729)],[0,0,0,0,0,0,0,0,387420489,0,0,(-14348907),0],[0,0,0,0,0,0,0,0,0,729,14348907,0,0],[0,0,0,0,0,0,0,0,0,729,0,0,0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2,3,4]),8191),((1,[0,1,2]),8191),((2,[0,1,2,4,5]),8191),((3,[0,3,4,6]),8189),((4,[0,2,3,4,5,6,7]),8189),((5,[2,4,5,7]),8188),((6,[3,4,6,7,8,9]),8184),((7,[4,5,6,7,9,12]),8176),((8,[6,8,9,10]),8128),((9,[6,7,8,9,10,11,12]),8128),((10,[8,9,10,11]),8064),((11,[9,10,11,12]),7808),((12,[7,9,11,12]),6784)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187),(8,8183),(16,8175)],[(3,8188),(5,8186),(6,8185),(9,8182),(10,8181),(12,8179),(17,8174),(18,8173),(20,8171)],[(7,8184),(11,8180),(13,8178),(14,8177),(19,8172),(21,8170),(22,8169),(25,8166),(26,8165),(28,8163),(35,8156),(37,8154),(38,8153),(41,8150),(42,8149),(44,8147),(49,8142),(50,8141),(52,8139)],[(15,8176),(23,8168),(27,8164),(30,8161),(39,8152),(43,8148),(46,8145),(51,8140),(54,8137),(58,8133),(71,8120),(75,8116),(78,8113),(83,8108),(86,8105),(90,8101),(99,8092),(102,8089),(106,8085),(114,8077)],[(31,8160),(47,8144),(55,8136),(59,8132),(62,8129),(79,8112),(87,8104),(91,8100),(94,8097),(103,8088),(107,8084),(110,8081),(115,8076),(118,8073),(122,8069),(143,8048),(151,8040),(155,8036),(158,8033),(167,8024),(171,8020),(174,8017),(179,8012),(182,8009),(186,8005),(199,7992),(203,7988),(206,7985),(211,7980),(214,7977),(218,7973),(227,7964),(230,7961),(234,7957),(242,7949)],[(63,8128),(95,8096),(111,8080),(119,8072),(123,8068),(159,8032),(175,8016),(183,8008),(187,8004),(207,7984),(215,7976),(219,7972),(231,7960),(235,7956),(243,7948)],[(127,8064),(191,8000),(223,7968),(239,7952),(247,7944),(319,7872),(351,7840),(367,7824),(375,7816),(415,7776),(431,7760),(439,7752),(463,7728),(471,7720),(487,7704),(575,7616),(607,7584),(623,7568),(631,7560),(671,7520),(687,7504),(695,7496),(719,7472),(727,7464),(743,7448)],[(255,7936),(383,7808),(447,7744),(479,7712),(495,7696),(639,7552),(703,7488),(735,7456),(751,7440),(831,7360),(863,7328),(879,7312),(927,7264),(943,7248),(975,7216),(4223,3968),(4287,3904),(4319,3872),(4335,3856),(4415,3776),(4447,3744),(4463,3728),(4511,3680),(4527,3664),(4559,3632),(4671,3520),(4703,3488),(4719,3472),(4767,3424),(4783,3408),(4815,3376)],[(511,7680),(767,7424),(895,7296),(959,7232),(1279,6912),(1407,6784),(1471,6720),(1663,6528),(1727,6464),(1855,6336),(4351,3840),(4479,3712),(4543,3648),(4735,3456),(4799,3392),(4927,3264),(5247,2944),(5311,2880),(5439,2752),(5695,2496)],[(1023,7168),(1535,6656),(1791,6400),(1919,6272),(1983,6208),(2559,5632),(2815,5376),(2943,5248),(3007,5184),(3327,4864),(3455,4736),(3519,4672),(3711,4480),(3775,4416),(3903,4288),(4607,3584),(4863,3328),(4991,3200),(5055,3136),(5375,2816),(5503,2688),(5567,2624),(5759,2432),(5823,2368),(5951,2240),(6399,1792),(6527,1664),(6591,1600),(6783,1408),(6847,1344),(6975,1216),(7295,896),(7359,832),(7487,704),(7743,448)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(3967,4224),(5119,3072),(5631,2560),(5887,2304),(6015,2176),(6655,1536),(6911,1280),(7039,1152),(7423,768),(7551,640),(7807,384)],[(4095,4096),(6143,2048),(7167,1024),(7679,512),(8063,128)],[(8191,0)]]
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
end SevenPatch61
end

noncomputable section
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open HuckelGramGroundBridge73 HuckelGramPath73 HuckelGramGauge77 HuckelGramPacked74 HuckelGramPolyBase77 HuckelGramPolyAgg77 HuckelGramPolyPacked77 HuckelGramPolyFast78 HuckelGramPolyScalar78 HuckelGramPolyScalarBase78 HuckelGramPolyBound78 HuckelGramBridge73 HuckelGramLoss73 HuckelAssignmentCert68 HuckelCoefficientTable68
namespace SevenPatch64
def H:Finset (ℤ×ℤ):={(0,0),(0,1),(1,(-2)),(1,(-1)),(1,0),(2,(-1)),(2,0)}
def sites:Fin 26→ℤ×ℤ×Bool:=![((-1),(-1),false),((-1),0,false),((-1),0,true),((-1),1,false),((-1),1,true),(0,(-3),false),(0,(-2),false),(0,(-2),true),(0,(-1),false),(0,(-1),true),(0,0,false),(0,0,true),(0,1,true),(1,(-3),false),(1,(-3),true),(1,(-2),false),(1,(-2),true),(1,(-1),false),(1,(-1),true),(1,0,false),(1,0,true),(2,(-2),false),(2,(-2),true),(2,(-1),false),(2,(-1),true),(2,0,true)]
def lidx:Fin 13→Fin 26:=![0,1,3,5,6,8,10,13,15,17,19,21,23]
def ridx:Fin 13→Fin 26:=![7,14,16,9,22,18,24,25,20,11,12,4,2]
def lsite (i:Fin 13):ℤ×ℤ×Bool:=sites (lidx i)
def rsite (i:Fin 13):ℤ×ℤ×Bool:=sites (ridx i)
def lo:List (List (Fin 13)):=[[3,12],[9,11,12],[10,11],[0,1],[0,2,3],[3,5,9],[8,9,10],[1,2],[2,4,5],[5,6,8],[7,8],[4,6],[6,7]]
def E (i:Fin 13) (j:Fin 13):Prop:=j∈lo[i.val]?.getD []
instance (i:Fin 13) (j:Fin 13):Decidable (E i j):=by unfold E;infer_instance
def go:List (List (Fin 13)):=[[0,1,2,3],[0,1,2],[0,1,2,3,4,5],[0,2,3,5,9,12],[2,4,5,6],[2,3,4,5,6,8,9],[4,5,6,7,8],[6,7,8],[5,6,7,8,9,10],[3,5,8,9,10,11,12],[8,9,10,11],[9,10,11,12],[3,9,11,12]]
def opts (i:Fin 13):List (Fin 13):=go[i.val]?.getD []
def A (i j:Fin 13):Prop:=i≠j∧j∈opts i
instance (i j:Fin 13):Decidable (A i j):=by unfold A;infer_instance
def vl:List (List (Fin 13)):=[[0,3,4,4,0,0,0,0,0,0,0,0,0],[3,0,7,0,0,0,0,0,0,0,0,0,0],[4,7,0,4,8,8,0,0,0,0,0,0,0],[4,0,4,0,0,5,0,0,0,5,0,0,0],[0,0,8,0,0,8,11,0,0,0,0,0,0],[0,0,8,5,8,0,9,0,9,5,0,0,0],[0,0,0,0,11,9,0,12,9,0,0,0,0],[0,0,0,0,0,0,12,0,10,0,0,0,0],[0,0,0,0,0,9,9,10,0,6,6,0,0],[0,0,0,5,0,5,0,0,6,0,6,1,1],[0,0,0,0,0,0,0,0,6,6,0,2,0],[0,0,0,0,0,0,0,0,0,1,2,0,1],[0,0,0,0,0,0,0,0,0,1,0,1,0]]
def via (i j:Fin 13):Fin 13:=(vl[i.val]?.getD [])[j.val]?.getD 0
def d (i:Fin 13):ℕ:=([2,2,3,3,2,3,3,2,3,3,2,2,2]:List ℕ)[i.val]?.getD 0
def es:List (Fin 26×Fin 26):=[(0,9),(1,11),(13,14),(15,16),(17,18),(21,22),(23,25)]
def pathList:List (List (Fin 26×Fin 26)) :=[[(12,3),(3,4),(4,1),(1,2),(2,0)],[(12,3),(3,4),(4,1)],[(12,3),(3,4),(4,1),(1,2)],[(12,3)],[(12,3),(3,4)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5)],[(12,10),(10,11),(11,8),(8,9),(9,6)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,7)],[(12,10),(10,11),(11,8)],[(12,10),(10,11),(11,8),(8,9)],[(12,10)],[(12,10),(10,11)],[],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,16),(16,13)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,7),(7,5),(5,14)],[(12,10),(10,11),(11,8),(8,18),(18,15)],[(12,10),(10,11),(11,8),(8,9),(9,6),(6,16)],[(12,10),(10,20),(20,17)],[(12,10),(10,11),(11,8),(8,18)],[(12,10),(10,20),(20,19)],[(12,10),(10,20)],[(12,10),(10,20),(20,17),(17,24),(24,21)],[(12,10),(10,11),(11,8),(8,18),(18,15),(15,22)],[(12,10),(10,20),(20,17),(17,24),(24,23)],[(12,10),(10,20),(20,17),(17,24)],[(12,10),(10,20),(20,19),(19,25)]]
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
def alloc:List (List (Allocation ℤ)):=[[],[],[],[],[],[],[(373071582,(-14348907),387420489,2),(14368590,551124,13817466,2),(551150,19709,531441,2),(531440,(-27),531467,2)],[(373071582,(-14348907),387420489,26),(14368590,551124,13817466,20),(551150,19709,531441,20),(531440,(-27),531467,26)],[(386889049,(-531467),387420516,2),(386869339,(-551124),387420463,2),(373071609,(-14348907),387420516,2),(373071582,(-14348907),387420489,128),(373071556,(-14348933),387420489,2),(373051873,(-14348933),387400806,2),(14369319,551853,13817466,2),(14368590,551124,13817466,76),(14368589,551097,13817492,2),(14368563,551124,13817439,2),(14348906,531467,13817439,2),(551879,20438,531441,2),(551150,19709,531441,76),(531440,(-27),531467,128)],[(386889049,(-531414),387420463,18),(386869339,(-19709),386889048,12),(373072311,(-13816737),386889048,2),(373071609,(-13817439),386889048,18),(373071582,(-13817466),386889048,298),(373071556,(-13817492),386889048,16),(373070853,(-13818195),386889048,2),(373051873,(-13837175),386889048,14),(14369319,532170,13837149,14),(14368590,531441,13837149,136),(14368589,531414,13837175,14),(14368563,531414,13837149,12),(14348906,531414,13817492,16),(551879,19709,532170,14),(551150,19709,531441,136),(532169,755,531414,2),(531440,26,531414,298),(530711,(-703),531414,2)],[(386889049,(-531467),387420516,52),(386869339,(-531467),387400806,24),(386868610,(-551853),387420463,2),(373072311,(-13816737),386889048,12),(373071609,(-13817439),386889048,52),(373071582,(-531441),373603023,332),(373071556,(-531467),373603023,42),(373070853,(-532170),373603023,12),(373051873,(-531467),373583340,34),(373051144,(-551853),373602997,2),(14369319,531441,13837878,32),(14369318,551853,13817465,2),(14369292,551853,13817439,2),(14368590,531441,13837149,114),(14368589,19682,14348907,34),(14368563,19656,14348907,24),(14348906,531467,13817439,42),(551879,20412,531467,32),(551150,19709,531441,114),(532169,702,531467,12),(531440,(-1),531441,332),(530711,(-756),531467,12)],[(386889778,(-530738),387420516,2),(386889049,(-26),386889075,54),(386888320,(-551852),387440172,2),(386869339,(-19709),386889048,18),(386868610,(-551853),387420463,6),(373072338,(-530712),373603050,2),(373072311,(-531441),373603752,20),(373072285,(-14348907),387421192,2),(373071609,(-14348907),387420516,1),(373071609,(-13817439),386889048,53),(373071582,(-14348907),387420489,156),(373071556,(-13817466),386889022,40),(373070880,(-14348880),387419760,2),(373070853,(-531441),373602294,20),(373070827,(-14349662),387420489,2),(373051873,(-551123),373602996,32),(373051144,(-13837904),386889048,8),(14369319,532170,13837149,26),(14369318,20411,14348907,8),(14369292,(-373051926),387421218,6),(14368590,531441,13837149,38),(14368589,531414,13837175,32),(14368563,20385,14348178,18),(14349635,702,14348933,2),(14348906,26,14348880,40),(14348177,(-703),14348880,2),(551879,(-386889022),387440901,21),(551879,26,551853,5),(551150,19683,531467,38),(532169,(-1),532170,20),(531440,26,531414,156),(530711,(-13817467),14348178,6),(530711,(-756),531467,14)],[(386889778,(-531467),387421245,4),(386889049,(-531414),387420463,14),(386888320,(-728),386889048,4),(386869339,(-551123),387420462,4),(386868610,(-551852),387420462,4),(373072338,(-530712),373603050,4),(373072311,(-14348880),387421191,8),(373072285,20385,373051900,4),(373071609,(-13817466),386889075,3),(373071609,(-531414),373603023,11),(373071582,(-14348907),387420489,22),(373071556,(-13817492),386889048,8),(373070880,(-532170),373603050,4),(373070853,(-531441),373602294,8),(373070827,(-13817492),386888319,4),(373051873,(-530738),373582611,8),(373051144,(-13837904),386889048,2),(373051144,(-13818221),386869365,6),(14369319,(-373051926),387421245,4),(14369318,551853,13817465,8),(14369292,551853,13817439,4),(14368590,530712,13837878,4),(14368589,530685,13837904,8),(14368563,551097,13817466,4),(14349635,532196,13817439,4),(14348906,(-27),14348933,8),(14348177,531467,13816710,4),(551879,(-386868636),387420515,2),(551879,20412,531467,2),(551150,(-13817466),14368616,4),(532169,(-13816711),14348880,6),(532169,(-1),532170,2),(531440,(-386889075),387420515,22),(530711,(-1),530712,8)],[]]
def as (k:ℕ):List (Allocation ℤ):=alloc[k]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hA (k:Fin 14):∀ a∈as k.val,SevenLoss.splitOK 13 es.length a:=by fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def expectedTable : PTable :=HuckelGramMemoCert105.decodeEnc 221147 14 [(387440928,49577925143749308838110640412483068710264489800747964996399154818750000000),(387440927,49578149328373135273908014430557352917664578994765640855290438946406250000),(387440901,99157195398536210946658492601388081141119353339394038440597974014200000000),(387440900,49577813051564112161430683753050443312185578247196043324114086902343750000),(387440874,49577925143749308838110640412483068710264489800747964996399154818750000000),(387440199,49578261421318631770895938571717507469158305273785287845739924675250000000),(387440198,49578485607463059566297299211003509514988321039019506073232211566043750000),(387440172,99157867962798487316728772361112374737353852889946640766120706424008000000),(387440171,49578149328373135273908014430557352917664578994765640855290438946406250000),(387440145,49578261421318631770895938571717507469158305273785287845739924675250000000),(387421245,49578821882751481319170643267298701282037395215372561235807560846968750000),(387421244,49578373514010694039456526747994097258242804488290946421989439232105468750),(387421219,49578037235681073005347426254280763128580079780259982279040924389550781250),(387421218,148739155898460787452381813236689021442868173610711391708591661660369250000),(387421217,49578037235681073005347426254280763128580079780259982279040924389550781250),(387421192,49578373514010694039456526747994097258242804488290946421989439232105468750),(387421191,49578821882751481319170643267298701282037395215372561235807560846968750000),(387420516,148739043803234389775481934992589619899529706035007477031376755355950500000),(387420515,99158092150463523347686326261423878223378143938570344031493504942307062500),(387420490,99157419584680635304087636435668789872703166493873080911261420940348437500),(387420489,396646604575987372417136098868057919927253033082286305907714241787828586000),(387420488,99157419584680635304087636435668789872703166493873080911261420940348437500),(387420463,99158092150463523347686326261423878223378143938570344031493504942307062500),(387420462,148739043803234389775481934992589619899529706035007477031376755355950500000),(387419787,49578821882751481319170643267298701282037395215372561235807560846968750000),(387419786,49578373514010694039456526747994097258242804488290946421989439232105468750),(387419761,49578037235681073005347426254280763128580079780259982279040924389550781250),(387419760,148739155898460787452381813236689021442868173610711391708591661660369250000),(387419759,49578037235681073005347426254280763128580079780259982279040924389550781250),(387419734,49578373514010694039456526747994097258242804488290946421989439232105468750),(387419733,49578821882751481319170643267298701282037395215372561235807560846968750000),(387400833,49578261421318631770895938571717507469158305273785287845739924675250000000),(387400807,49578149328373135273908014430557352917664578994765640855290438946406250000),(387400806,99157867962798487316728772361112374737353852889946640766120706424008000000),(387400780,49578485607463059566297299211003509514988321039019506073232211566043750000),(387400779,49578261421318631770895938571717507469158305273785287845739924675250000000),(387400104,49577925143749308838110640412483068710264489800747964996399154818750000000),(387400078,49577813051564112161430683753050443312185578247196043324114086902343750000),(387400077,99157195398536210946658492601388081141119353339394038440597974014200000000),(387400051,49578149328373135273908014430557352917664578994765640855290438946406250000),(387400050,49577925143749308838110640412483068710264489800747964996399154818750000000),(386889804,448368740787279714116519304604023794590727081614813818121614863281250),(386889778,(-224184116960843916742501230319816394501533063938954926837487207031250)),(386889777,896741536506170415127775389810543380968285348768315817124949399218750),(386889751,448368740787279714116519304604023794590727081614813818121614863281250),(386889075,49580503279721705859716878478301058611958272618802112582011422781633437500),(386889049,(-784650365041823486309415319645278480193031304476351339773191035937500)),(386889048,49582633070015881958498273081441963104912940015161679594971441866207212500),(386889022,1569302504126683954324448630484939997224553193361987153373442683437500),(386888346,448368740787279714116519304604023794590727081614813818121614863281250),(386888320,(-224184116960843916742501230319816394501533063938954926837487207031250)),(386888319,896741536506170415127775389810543380968285348768315817124949399218750),(386888293,448368740787279714116519304604023794590727081614813818121614863281250),(386869392,49578261421318631770895938571717507469158305273785287845739924675250000000),(386869366,49578261421318631770895938571717507469158305273785287845739924675250000000),(386869365,49578821887313288835962592965742345084845321030439955254061238036103750000),(386869339,(-224186144427795401360639286002045830015765234218227492286890793750000)),(386868663,49577925143749308838110640412483068710264489800747964996399154818750000000),(386868637,49577925143749308838110640412483068710264489800747964996399154818750000000),(386868636,49578485605942458206693312589791791676558394467802963704631208802906250000),(386868610,(-224184623826435797374018074284207400089194017675858891284127656250000)),(373603779,49578037235681073005347426254280763128580079780259982279040924389550781250),(373603778,49578037235681073005347426254280763128580079780259982279040924389550781250),(373603753,49577700959632347994193897911252748893869988267684026041472317331542968750),(373603752,148736577744241139735735610380474400760219562456815239678245333831379687500),(373603751,49577700959632347994193897911252748893869988267684026041472317331542968750),(373603726,49578037235681073005347426254280763128580079780259982279040924389550781250),(373603725,49578037235681073005347426254280763128580079780259982279040924389550781250),(373603050,99157419584680635304087636435668789872703166493873080911261420940348437500),(373603049,99157083307111312371302338276434351113809351020835758061920651083848437500),(373603024,99156410748171169123172183186068435862639160308089562089258200823164062500),(373603023,297478199725011167499255933805970647803852030692691772969225912095848525000),(373603022,99156410748171169123172183186068435862639160308089562089258200823164062500),(373602997,99157083307111312371302338276434351113809351020835758061920651083848437500),(373602996,99157419584680635304087636435668789872703166493873080911261420940348437500),(373602321,49578037235681073005347426254280763128580079780259982279040924389550781250),(373602320,49578037235681073005347426254280763128580079780259982279040924389550781250),(373602295,49577700959632347994193897911252748893869988267684026041472317331542968750),(373602294,148736577744241139735735610380474400760219562456815239678245333831379687500),(373602293,49577700959632347994193897911252748893869988267684026041472317331542968750),(373602268,49578037235681073005347426254280763128580079780259982279040924389550781250),(373602267,49578037235681073005347426254280763128580079780259982279040924389550781250),(373583367,49578149328373135273908014430557352917664578994765640855290438946406250000),(373583341,49578037235681073005347426254280763128580079780259982279040924389550781250),(373583340,99157643773866272694649176957192011197157384113713326545235222221785000000),(373583314,49578373514010694039456526747994097258242804488290946421989439232105468750),(373583313,49578149328373135273908014430557352917664578994765640855290438946406250000),(373582638,49577813051564112161430683753050443312185578247196043324114086902343750000),(373582612,49577700959632347994193897911252748893869988267684026041472317331542968750),(373582611,99156971211124616593078657697856054199701974210138202091097999793375000000),(373582585,49578037235681073005347426254280763128580079780259982279040924389550781250),(373582584,49577813051564112161430683753050443312185578247196043324114086902343750000),(373072338,(-224184116960843916742501230319816394501533063938954926837487207031250)),(373072312,112091931764167236785841797694418315589979512017282641769570800781250),(373072311,(-448370261385201345886335511028547978314687542981425590284413355468750)),(373072285,(-224184116960843916742501230319816394501533063938954926837487207031250)),(373071609,(-784650365041823486309415319645278480193031304476351339773191035937500)),(373071583,224186144424357429143834280708731583813154479042470663446926148437500),(373071582,(-1233031017236693417118440481953679582532643430170808837303547744562500)),(373071556,(-448372795718890701011256085206519586377558267153501999003334535937500)),(373070880,(-224184116960843916742501230319816394501533063938954926837487207031250)),(373070854,112091931764167236785841797694418315589979512017282641769570800781250),(373070853,(-448370261385201345886335511028547978314687542981425590284413355468750)),(373070827,(-224184116960843916742501230319816394501533063938954926837487207031250)),(373051926,49578261421318631770895938571717507469158305273785287845739924675250000000),(373051900,49578373514010694039456526747994097258242804488290946421989439232105468750),(373051899,49578821887313288835962592965742345084845321030439955254061238036103750000),(373051873,(-448371781986560949872956722746386408241258759523794191287176492968750)),(373051197,49577925143749308838110640412483068710264489800747964996399154818750000000),(373051171,49578037235681073005347426254280763128580079780259982279040924389550781250),(373051170,49578485605942458206693312589791791676558394467802963704631208802906250000),(373051144,(-448368740787279714116519304604023794590727081614813818121614863281250)),(14369345,448369754519609465254818667064156972727026589244521625837772906250000),(14369319,(-224187158160125152498938648462179008152064741847935300003048836718750)),(14369318,(-448368740787279714116519304604023794590727081614813818121614863281250)),(14369292,(-224184623826435797374018074284207400089194017675858891284127656250000)),(14368616,448372795725766653217895898990121350726270440096171278512198903750000),(14368590,(-224188678778674656434751476942272915001100775642918791516956895031250)),(14368589,(-448371781986560949872956722746386408241258759523794191287176492968750)),(14368563,(-224186144427795401360639286002045830015765234218227492286890793750000)),(14349662,448368740787279714116519304604023794590727081614813818121614863281250),(14349636,896741536506170415127775389810543380968285348768315817124949399218750),(14349635,(-224184116960843916742501230319816394501533063938954926837487207031250)),(14349609,448368740787279714116519304604023794590727081614813818121614863281250),(14348933,896746605179279087708990677418737194481761369899238035248778983437500),(14348907,2466064822275684478780493526655031993561160728785597757603370155462500),(14348906,(-448372795718890701011256085206519586377558267153501999003334535937500)),(14348880,1569302504126683954324448630484939997224553193361987153373442683437500),(14348204,448368740787279714116519304604023794590727081614813818121614863281250),(14348178,896741536506170415127775389810543380968285348768315817124949399218750),(14348177,(-224184116960843916742501230319816394501533063938954926837487207031250)),(14348151,448368740787279714116519304604023794590727081614813818121614863281250),(13837905,49578149328373135273908014430557352917664578994765640855290438946406250000),(13837904,49578821882751481319170643267298701282037395215372561235807560846968750000),(13837878,99158316330778952429266930714507537533138263205044419002161063043527968750),(13837877,49578037235681073005347426254280763128580079780259982279040924389550781250),(13837851,49578149328373135273908014430557352917664578994765640855290438946406250000),(13837176,49578485607463059566297299211003509514988321039019506073232211566043750000),(13837175,49579158166403213128351877746188501682169063074693820472003010655741250000),(13837149,99158988902644297481051371973634461405093018828717978856783804359532181250),(13837148,49578373514010694039456526747994097258242804488290946421989439232105468750),(13837122,49578485607463059566297299211003509514988321039019506073232211566043750000),(13818222,49578373514010694039456526747994097258242804488290946421989439232105468750),(13818221,49578821882751481319170643267298701282037395215372561235807560846968750000),(13818196,49578037235681073005347426254280763128580079780259982279040924389550781250),(13818195,148739155898460787452381813236689021442868173610711391708591661660369250000),(13818194,49578037235681073005347426254280763128580079780259982279040924389550781250),(13818169,49578821882751481319170643267298701282037395215372561235807560846968750000),(13818168,49578373514010694039456526747994097258242804488290946421989439232105468750),(13817493,99158092150463523347686326261423878223378143938570344031493504942307062500),(13817492,99158652617218473357108741497362461390715625708519794088699727251230500000),(13817467,99157083307111312371302338276434351113809351020835758061920651083848437500),(13817466,297484028667661218366563704117086493247177419145290195032057472454037216000),(13817465,99157083307111312371302338276434351113809351020835758061920651083848437500),(13817440,99158652617218473357108741497362461390715625708519794088699727251230500000),(13817439,99158092150463523347686326261423878223378143938570344031493504942307062500),(13816764,49578373514010694039456526747994097258242804488290946421989439232105468750),(13816763,49578821882751481319170643267298701282037395215372561235807560846968750000),(13816738,49578037235681073005347426254280763128580079780259982279040924389550781250),(13816737,148739155898460787452381813236689021442868173610711391708591661660369250000),(13816736,49578037235681073005347426254280763128580079780259982279040924389550781250),(13816711,49578821882751481319170643267298701282037395215372561235807560846968750000),(13816710,49578373514010694039456526747994097258242804488290946421989439232105468750),(551879,(-224187158160125152498938648462179008152064741847935300003048836718750)),(551853,49579046074471448961115091904390807263853473095181803189361241084940468750),(551852,49578485605942458206693312589791791676558394467802963704631208802906250000),(551826,49578485605942458206693312589791791676558394467802963704631208802906250000),(551150,(-224188678778674656434751476942272915001100775642918791516956895031250)),(551124,49579382359643830261666809011224897644754970888695773622191017567083681250),(551123,49578821887313288835962592965742345084845321030439955254061238036103750000),(551097,49578821887313288835962592965742345084845321030439955254061238036103750000),(532196,896741536506170415127775389810543380968285348768315817124949399218750),(532170,1793491182912234562965839921210814676574366141947575224399263946281250),(532169,(-448370261385201345886335511028547978314687542981425590284413355468750)),(532143,896741536506170415127775389810543380968285348768315817124949399218750),(531467,2466064822275684478780493526655031993561160728785597757603370155462500),(531441,49585659644677272003730733254490821584923560410138138178679668760255494750),(531440,(-1233031017236693417118440481953679582532643430170808837303547744562500)),(531414,49582633070015881958498273081441963104912940015161679594971441866207212500),(530738,896741536506170415127775389810543380968285348768315817124949399218750),(530712,1793491182912234562965839921210814676574366141947575224399263946281250),(530711,(-448370261385201345886335511028547978314687542981425590284413355468750)),(530685,896741536506170415127775389810543380968285348768315817124949399218750),(20439,99157195398536210946658492601388081141119353339394038440597974014200000000),(20438,99158316330778952429266930714507537533138263205044419002161063043527968750),(20412,198318089896713451135662506669432529919025467838253447189234122661483181250),(20411,99156971211124616593078657697856054199701974210138202091097999793375000000),(20385,99157195398536210946658492601388081141119353339394038440597974014200000000),(19710,99157867962798487316728772361112374737353852889946640766120706424008000000),(19709,99158988902644297481051371973634461405093018828717978856783804359532181250),(19683,198319435050328288157808329619063872047483556874630738644998255386562444750),(19682,99157643773866272694649176957192011197157384113713326545235222221785000000),(19656,99157867962798487316728772361112374737353852889946640766120706424008000000),(756,148739155898460787452381813236689021442868173610711391708591661660369250000),(755,148739155898460787452381813236689021442868173610711391708591661660369250000),(730,148736577744241139735735610380474400760219562456815239678245333831379687500),(729,446231143289435442167280775482252063016305713176188050083015351277801381000),(728,148736577744241139735735610380474400760219562456815239678245333831379687500),(703,148739155898460787452381813236689021442868173610711391708591661660369250000),(702,148739155898460787452381813236689021442868173610711391708591661660369250000),(27,396646604575987372417136098868057919927253033082286305907714241787828586000),(26,297484028667661218366563704117086493247177419145290195032057472454037216000),(1,297478199725011167499255933805970647803852030692691772969225912095848525000),(0,570200561233357564791444681607960203843202023214647162533557537620031490966)]
def codeData:List (List ℤ):=[[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,729,0,0,0,0,0,0,0,0,0,0],[0,(-729),0,0,19683,19683,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,(-19683),0,0,0,14348907,0,0,0,0,0,0],[0,0,(-19683),0,0,0,531441,0,531441,0,0,0,0],[0,0,0,0,(-14348907),(-531441),0,(-387420489),0,0,0,0,0],[0,0,0,0,0,0,387420489,0,0,0,0,0,0],[0,0,0,0,0,(-531441),0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,27,27],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,(-27),0,0,0],[0,0,0,(-1),0,0,0,0,0,(-27),0,0,0]]
def code (i j:Fin 13):ℤ:=(codeData[i.val]?.getD [])[j.val]?.getD 0
def preRows:List (HuckelAssignmentEnum68.Row (Fin 13)×ℕ):=[((0,[0,1,2,3]),8191),((1,[0,1,2]),8191),((2,[0,1,2,3,4,5]),8191),((3,[0,2,3,5,9,12]),8189),((4,[2,4,5,6]),8188),((5,[2,3,4,5,6,8,9]),8188),((6,[4,5,6,7,8]),8184),((7,[6,7,8]),8168),((8,[5,6,7,8,9,10]),8168),((9,[3,5,8,9,10,11,12]),7976),((10,[8,9,10,11]),7944),((11,[9,10,11,12]),7688),((12,[3,9,11,12]),6664)]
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
def plan:List (List HuckelGramMemo105.Key):=[[(0,8191)],[(1,8190),(2,8189),(4,8187),(8,8183)],[(3,8188),(5,8186),(6,8185),(9,8182),(10,8181),(12,8179)],[(7,8184),(11,8180),(13,8178),(14,8177),(19,8172),(21,8170),(22,8169),(25,8166),(26,8165),(28,8163),(35,8156),(37,8154),(38,8153),(41,8150),(42,8149),(44,8147)],[(15,8176),(23,8168),(27,8164),(30,8161),(39,8152),(43,8148),(46,8145),(51,8140),(54,8137),(58,8133),(519,7672),(523,7668),(526,7665),(531,7660),(534,7657),(538,7653),(547,7644),(550,7641),(554,7637),(4103,4088),(4107,4084),(4110,4081),(4115,4076),(4118,4073),(4122,4069),(4131,4060),(4134,4057),(4138,4053)],[(31,8160),(47,8144),(55,8136),(59,8132),(79,8112),(87,8104),(91,8100),(103,8088),(107,8084),(115,8076),(527,7664),(535,7656),(539,7652),(551,7640),(555,7636),(563,7628),(583,7608),(587,7604),(595,7596),(611,7580),(4111,4080),(4119,4072),(4123,4068),(4135,4056),(4139,4052),(4147,4044),(4167,4024),(4171,4020),(4179,4012),(4195,3996)],[(63,8128),(95,8096),(111,8080),(119,8072),(123,8068),(287,7904),(303,7888),(311,7880),(315,7876),(335,7856),(343,7848),(347,7844),(359,7832),(363,7828),(371,7820),(543,7648),(559,7632),(567,7624),(571,7620),(591,7600),(599,7592),(603,7588),(615,7576),(619,7572),(627,7564),(783,7408),(791,7400),(795,7396),(807,7384),(811,7380),(819,7372),(839,7352),(843,7348),(851,7340),(867,7324),(4127,4064),(4143,4048),(4151,4040),(4155,4036),(4175,4016),(4183,4008),(4187,4004),(4199,3992),(4203,3988),(4211,3980),(4367,3824),(4375,3816),(4379,3812),(4391,3800),(4395,3796),(4403,3788),(4423,3768),(4427,3764),(4435,3756),(4451,3740),(4623,3568),(4631,3560),(4635,3556),(4647,3544),(4651,3540),(4659,3532),(4679,3512),(4683,3508),(4691,3500),(4707,3484)],[(127,8064),(191,8000),(223,7968),(239,7952),(247,7944),(319,7872),(351,7840),(367,7824),(375,7816),(415,7776),(431,7760),(439,7752),(463,7728),(471,7720),(487,7704),(575,7616),(607,7584),(623,7568),(631,7560),(671,7520),(687,7504),(695,7496),(719,7472),(727,7464),(743,7448),(799,7392),(815,7376),(823,7368),(847,7344),(855,7336),(871,7320),(911,7280),(919,7272),(935,7256),(967,7224),(4159,4032),(4191,4000),(4207,3984),(4215,3976),(4255,3936),(4271,3920),(4279,3912),(4303,3888),(4311,3880),(4327,3864),(4383,3808),(4399,3792),(4407,3784),(4431,3760),(4439,3752),(4455,3736),(4495,3696),(4503,3688),(4519,3672),(4551,3640),(4639,3552),(4655,3536),(4663,3528),(4687,3504),(4695,3496),(4711,3480),(4751,3440),(4759,3432),(4775,3416),(4807,3384),(4879,3312),(4887,3304),(4903,3288),(4935,3256)],[(255,7936),(383,7808),(447,7744),(479,7712),(503,7688),(639,7552),(703,7488),(735,7456),(759,7432),(831,7360),(863,7328),(887,7304),(927,7264),(951,7240),(983,7208),(4223,3968),(4287,3904),(4319,3872),(4343,3848),(4415,3776),(4447,3744),(4471,3720),(4511,3680),(4535,3656),(4567,3624),(4703,3488),(4727,3464),(4767,3424),(4791,3400),(4823,3368),(4895,3296),(4919,3272),(4951,3240),(5015,3176)],[(511,7680),(767,7424),(895,7296),(959,7232),(991,7200),(1015,7176),(1279,6912),(1407,6784),(1471,6720),(1503,6688),(1527,6664),(1663,6528),(1727,6464),(1759,6432),(1783,6408),(1855,6336),(1887,6304),(1911,6280),(1951,6240),(1975,6216),(2007,6184),(4351,3840),(4479,3712),(4543,3648),(4575,3616),(4599,3592),(4735,3456),(4799,3392),(4831,3360),(4855,3336),(4927,3264),(4959,3232),(4983,3208),(5023,3168),(5047,3144),(5079,3112),(5247,2944),(5311,2880),(5343,2848),(5367,2824),(5439,2752),(5471,2720),(5495,2696),(5535,2656),(5559,2632),(5591,2600),(5727,2464),(5751,2440),(5791,2400),(5815,2376),(5847,2344),(5919,2272),(5943,2248),(5975,2216),(6039,2152)],[(1023,7168),(1535,6656),(1791,6400),(2015,6176),(2039,6152),(2559,5632),(2815,5376),(3039,5152),(3063,5128),(3327,4864),(3551,4640),(3575,4616),(3807,4384),(3831,4360),(4055,4136),(4607,3584),(4863,3328),(5087,3104),(5111,3080),(5375,2816),(5599,2592),(5623,2568),(5855,2336),(5879,2312),(6103,2088),(6399,1792),(6623,1568),(6647,1544),(6879,1312),(6903,1288),(7127,1064),(7391,800),(7415,776),(7639,552),(7895,296)],[(2047,6144),(3071,5120),(3583,4608),(3839,4352),(4087,4104),(5119,3072),(5631,2560),(5887,2304),(6135,2056),(6655,1536),(6911,1280),(7159,1032),(7423,768),(7671,520),(7927,264)],[(4095,4096),(6143,2048),(7167,1024),(7679,512),(8183,8)],[(8191,0)]]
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
end SevenPatch64
end

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy HuckelPureIso74
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro H hb h7 hc hd _ _ hp θ hs _
  obtain ⟨j,e,ha,he⟩ := SevenCell.exhaust H hb h7 hp
  have hn : (verts (SevenCell.S7 j)).card = 26 := by
    rw [← SevenCell.verts_card e, he]
    exact hc
  have hf : SevenCell.four (SevenCell.S7 j) < 2 := by
    rw [← SevenCell.four_map e ha, he]
    exact hd
  have hz : ZeroFlux (SevenCell.S7 j) := by
    rcases SevenCell.few j hn hf with rfl | rfl | rfl | rfl | rfl
    · exact SevenPatch34.energy
    · exact SevenPatch59.energy
    · exact SevenPatch60.energy
    · exact SevenPatch61.energy
    · exact SevenPatch64.energy
  rw [← he]
  exact zeroFlux_map e _ hz θ hs
