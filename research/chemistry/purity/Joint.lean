import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

/-!
# Joint three-copy inequalities for fermionic purity
@bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
Adapted from Aquila §8, https://hexagonmath.org/2612.05730 and the
merged parent by @mrjohnson27 (Apache 2.0). Thanks to @retiredrats
for the parity observation on the desk.
The joint certificate uses all three symmetries, pairing expansions
across distinct anchored matrices. The coefficients are verified in
the Lean kernel. No numerical optimizer is required to check them.
-/

/- Joint contractions for the fermionic reduced density matrix problem.
Based on Wren Aquila, https://hexagonmath.org/2612.05730 §8, and the
merged parent formalization by @mrjohnson27 (Apache 2.0, 2026).
Source: https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean
The two free groups need only be ordered at the level of a single
Johnson expansion. Their smaller size k may exceed the anchor a. -/
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
open JohnsonGenerating
open private JohnsonGenerating.ev JohnsonGenerating.Vertex JohnsonGenerating.A JohnsonGenerating.wordDist JohnsonGenerating.baseVertex JohnsonGenerating.gram JohnsonGenerating.triple JohnsonGenerating.exchange JohnsonGenerating.realInner JohnsonGenerating.permVertex from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkScale.scale from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

namespace JointAquila
theorem signedWeights (k a : ℕ) (c : Fin (k+1)) (hk : c.val ≤ a)
    (G : Matrix (JohnsonGenerating.Vertex (k+(k+a-c.val)) k) (JohnsonGenerating.Vertex (k+(k+a-c.val)) k) ℝ) (hG : G.PosSemidef)
    (scale : ℝ) (hscale : 0 ≤ scale) :
    ∃ u : Fin (k+1) → ℝ, (∀ i,0 ≤ u i) ∧ ∀ b : Fin (k+1),
      scale*(-1:ℝ)^b.val*(G*JohnsonGenerating.A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ) := by
  have hc:=c.isLt
  have hm : k ≤ k+a-c.val := by omega
  obtain ⟨w,hw,h⟩ := johnson_weights k (k+a-c.val) hm G hG
  let u (i : Fin (k+1)) := scale*w (Fin.rev i)
  refine ⟨u,?_,?_⟩
  · intro i; exact mul_nonneg hscale (hw _)
  intro b
  rw [h,Finset.mul_sum,← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have hi:=i.isLt
  have hrev : (Fin.rev i).val=k-i.val := by simp [Fin.rev]
  have he : JohnsonGenerating.ev (Fin.rev i).val (k-(Fin.rev i).val) (k+a-c.val-(Fin.rev i).val) b.val =
      JohnsonGenerating.ev (k-i.val) i.val (a-c.val+i.val) b.val := by
    rw [hrev,show k-(k-i.val)=i.val by omega,show k+a-c.val-(k-i.val)=a-c.val+i.val by omega]
  change scale*(-1:ℝ)^b.val*(w (Fin.rev i)*JohnsonGenerating.ev (Fin.rev i).val (k-(Fin.rev i).val) (k+a-c.val-(Fin.rev i).val) b.val)=u i*(AquilaGeneral.V k a c i b:ℝ)
  rw [he,← sign_ev]
  unfold u
  ring


noncomputable def jointM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
    (c : Fin (k+1)) (hk : c.val ≤ a) (b : Fin (k+1)) : ℝ :=
  let F := JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
  let π:=JohnsonGenerating.exchange k (k+a-c.val) b.val (Nat.le_of_lt_succ b.isLt) (by have := c.isLt; have := b.isLt; omega)
  (FermionNetworkScale.scale (k+a) k c.val b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2))

/- Exact nonnegative coefficient weights for the physical swap expectation
 for every c, at all orbital dimensions and cuts. -/
theorem jointWeights {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (c : Fin (k+1)) (hk : c.val ≤ a) :
    ∃ u : Fin (k+1)→ℝ, (∀ i,0 ≤ u i) ∧
      (∀ b : Fin (k+1), (((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)/(Fintype.card (JohnsonGenerating.Vertex (k+(k+a-c.val)) k):ℝ))*(-1:ℝ)^b.val*(JohnsonGenerating.gram (JohnsonGenerating.baseVertex k (k+a-c.val)) (JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt))*JohnsonGenerating.A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) ∧
      (∀ b : Fin (k+1),jointM Ψ c hk b=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) := by
  let m:=k+a-c.val
  have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
  have hm : k ≤ m := by dsimp [m]; omega
  let base := JohnsonGenerating.baseVertex k m
  let F := JohnsonGenerating.triple Ψ c.val hc
  let G:=JohnsonGenerating.gram base F
  let Nc : ℝ := ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)
  let Nv : ℝ := Fintype.card (JohnsonGenerating.Vertex (k+m) k)
  letI : Nonempty (JohnsonGenerating.Vertex (k+m) k) := ⟨base⟩
  have hNv : 0 < Nv := by dsimp [Nv]; exact_mod_cast Fintype.card_pos
  have hNc : 0 ≤ Nc := by dsimp [Nc]; positivity
  have hF := triple_stabilizer Ψ ha c.val hc
  have hG := triple_gram Ψ ha c.val hc
  obtain ⟨u,hu,hw⟩ := signedWeights k a c hk G hG.1 (Nc/Nv) (div_nonneg hNc hNv.le)
  refine ⟨u,hu,hw,fun b=>?_⟩
  have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
  have hb' : b.val ≤ m := hb.trans hm
  let π := JohnsonGenerating.exchange k m b.val hb hb'
  have hd : JohnsonGenerating.wordDist base.val (JohnsonGenerating.permVertex π base).val=b.val := exchange_distance k m b.val hb hb'
  have ht := trace_valency hm b.val G hG.2 base (JohnsonGenerating.permVertex π base) hd
  have hg := exchange_gram b.val hb hb' F hF
  rw [← hw b,ht]
  change jointM Ψ c hk b = Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.gram (JohnsonGenerating.baseVertex k m) F (JohnsonGenerating.baseVertex k m) (JohnsonGenerating.permVertex π (JohnsonGenerating.baseVertex k m)))
  rw [hg]
  have hsign : (-1:ℝ)^b.val*(-1:ℝ)^b.val=1 := by rw [← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]; norm_num
  unfold jointM FermionNetworkScale.scale
  push_cast
  change ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) = _
  have he : Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*((-1:ℝ)^b.val*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)))) =
      Nc*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) := by
    calc
      _ = (Nc/Nv*Nv)*((-1:ℝ)^b.val*(-1:ℝ)^b.val)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hNv.ne',hsign,mul_one]
  rw [he]

end JointAquila
end

/- Joint contractions for the fermionic reduced density matrix problem.
Based on Wren Aquila, https://hexagonmath.org/2612.05730 §8, and the
merged parent formalization by @mrjohnson27 (Apache 2.0, 2026).
Source: https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean
The two free groups need only be ordered at the level of a single
Johnson expansion. Their smaller size k may exceed the anchor a. -/
section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
open FermionTensorNetwork FermionNetworkConcat FermionNineData FermionNetworkWords JohnsonGenerating
open private FermionTensorNetwork.RowSize FermionTensorNetwork.network FermionTensorNetwork.networkTerm FermionTensorNetwork.Cell FermionTensorNetwork.rowOrder from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNineData.W FermionNineData.Nine FermionNineData.sh FermionNineData.expandEquiv FermionNineData.cellWordsEquiv from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkWords.concat3 FermionNetworkWords.π1 FermionNetworkWords.π2 from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private JohnsonGenerating.exchangeEquiv JohnsonGenerating.exchange JohnsonGenerating.exchangeShapeFun JohnsonGenerating.exchangeShapePerm JohnsonGenerating.triple JohnsonGenerating.realInner from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionTripleExpansion.FreeData from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

namespace JointAquila
lemma joint_sh_size (k a c b : ℕ) (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k) : FermionTensorNetwork.RowSize (FermionNineData.sh k a c b) (k+a) := by
  intro i; fin_cases i <;> simp [FermionNineData.sh,Fin.sum_univ_succ] <;> omega

def joint_freeEquiv (k a c b d : ℕ) (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k) :
    ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d)) ≃ FermionNineData.W (k+(k+a-c)) d :=
  let m := k+a-c
  let e := JohnsonGenerating.exchangeEquiv k m b hb (by dsimp [m]; omega)
  let f := (Equiv.sumArrowEquivProdArrow (Fin (k-b)⊕Fin b) (Fin b⊕Fin (m-b)) (Fin d)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin (k-b)) (Fin b) (Fin d)).prodCongr
        (Equiv.sumArrowEquivProdArrow (Fin b) (Fin (m-b)) (Fin d)))
  f.symm.trans (Equiv.arrowCongr e (Equiv.refl (Fin d)))

lemma joint_free_left {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
    (joint_freeEquiv k a c b d hk hc hb w) ∘ Fin.castAdd (k+a-c)=
      Fin.append w.1.1 w.1.2 ∘ finCongr (by omega : k=k-b+b) := by
  funext i
  unfold joint_freeEquiv JohnsonGenerating.exchangeEquiv
  simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
  exact sumElim_append _ _ _

lemma joint_free_right {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
    (joint_freeEquiv k a c b d hk hc hb w) ∘ Fin.natAdd k=
      Fin.append w.2.1 w.2.2 ∘ finCongr (by omega : k+a-c=b+(k+a-c-b)) := by
  funext i
  unfold joint_freeEquiv JohnsonGenerating.exchangeEquiv
  simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
  exact sumElim_append _ _ _

lemma joint_free_exchange {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
    joint_freeEquiv k a c b d hk hc hb w ∘ JohnsonGenerating.exchange k (k+a-c) b hb (by omega) =
      joint_freeEquiv k a c b d hk hc hb ((w.1.1,w.2.1),(w.1.2,w.2.2)) := by
  funext i
  obtain ⟨x,rfl⟩ := (JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega)).surjective i
  rw [Function.comp_apply]
  have he : JohnsonGenerating.exchange k (k+a-c) b hb (by omega) (JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega) x)=
      JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega) (JohnsonGenerating.exchangeShapeFun x) := by simp [JohnsonGenerating.exchange,Equiv.permCongr_apply,JohnsonGenerating.exchangeShapePerm]
  rw [he]
  rcases x with (x|x)|(x|x) <;> simp [joint_freeEquiv,JohnsonGenerating.exchangeShapeFun,Equiv.arrowCongr_apply,Equiv.sumArrowEquivProdArrow]

private def joint_termNine {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FermionNineData.Nine k a c b d) : ℂ :=
  let X : FermionNineData.W (k-b) d := w.1.1.1.1
  let Y : FermionNineData.W b d := w.1.1.1.2
  let A : FermionNineData.W a d := w.1.1.2
  let Z : FermionNineData.W b d := w.1.2.1.1
  let V : FermionNineData.W (k+a-c-b) d := w.1.2.1.2
  let B : FermionNineData.W c d := w.1.2.2
  let A' : FermionNineData.W a d := w.2.1.1
  let B' : FermionNineData.W c d := w.2.1.2
  let L : FermionNineData.W (k-c) d := w.2.2
  (Ψ (FermionNetworkWords.concat3 (by omega) X Y A)*star (Ψ (FermionNetworkWords.concat3 (by omega) X Z A')))*
  (Ψ (FermionNetworkWords.concat3 (by omega) B Z V)*star (Ψ (FermionNetworkWords.concat3 (by omega) B' Y V)))*
  (Ψ (FermionNetworkWords.concat3 (by omega) B' L A')*star (Ψ (FermionNetworkWords.concat3 (by omega) B L A)))

/- Reading the physical nine-cell FermionTensorNetwork.network with the shared permutations
 (0,1,2), (2,0,1), (1,2,0) gives the six independent concatenated amplitudes. -/
theorem joint_term_expanded {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
    (w : FermionTensorNetwork.Cell (FermionNineData.sh k a c b)→Fin d) :
    FermionTensorNetwork.networkTerm Ψ (FermionNineData.sh k a c b) (sh_symmetric k a c b) (joint_sh_size k a c b hk hc hb) w=
    joint_termNine hk hc hb Ψ (FermionNineData.cellWordsEquiv (FermionNineData.sh k a c b) d w) := by
  let s:=FermionNineData.sh k a c b
  let hs:=sh_symmetric k a c b
  let h:=joint_sh_size k a c b hk hc hb
  change FermionTensorNetwork.networkTerm Ψ s hs h w=_
  unfold FermionTensorNetwork.networkTerm
  rw [Fin.prod_univ_three]
  rw [paired_concat_perm Ψ ha (s 0) (h 0) (FermionTensorNetwork.rowOrder h 0) (1:Equiv.Perm (Fin 3))]
  rw [paired_concat_perm Ψ ha (s 1) (h 1) (FermionTensorNetwork.rowOrder h 1) FermionNetworkWords.π1]
  rw [paired_concat_perm Ψ ha (s 2) (h 2) (FermionTensorNetwork.rowOrder h 2) FermionNetworkWords.π2]
  simp only [Equiv.Perm.one_apply,π1_zero,π1_one,π1_two,π2_zero,π2_one,π2_two]
  rfl

/- Reindex every cell independently into the nine-word product. -/
theorem joint_network_expanded {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) :
    FermionTensorNetwork.network Ψ (FermionNineData.sh k a c b) (sh_symmetric k a c b) (joint_sh_size k a c b hk hc hb) =
      ∑ w : FermionNineData.Nine k a c b d, joint_termNine hk hc hb Ψ w := by
  unfold FermionTensorNetwork.network
  rw [← Equiv.sum_comp (FermionNineData.cellWordsEquiv (FermionNineData.sh k a c b) d).symm]
  apply Finset.sum_congr rfl
  intro w _
  rw [joint_term_expanded hk hc hb Ψ ha,Equiv.apply_symm_apply]

noncomputable def joint_expandedTriple {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FermionTripleExpansion.FreeData k a c b d) (L : FermionNineData.W (k-c) d) : ℂ :=
  ∑ A : FermionNineData.W a d, ∑ B : FermionNineData.W c d,
    Ψ (FermionNetworkWords.concat3 (by omega) w.1.1 w.1.2 A)*Ψ (FermionNetworkWords.concat3 (by omega) B w.2.1 w.2.2)*
      star (Ψ (FermionNetworkWords.concat3 (by omega) B L A))

/- In the four explicit free blocks X,Y,Z,W, the physical contraction is
 the sum of three concatenated amplitudes, exactly the row factors of the
 nine-cell expansion. -/
theorem joint_triple_concat {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FermionTripleExpansion.FreeData k a c b d) (L : FermionNineData.W (k-c) d) :
    JohnsonGenerating.triple Ψ c hc (joint_freeEquiv k a c b d hk hc hb w,L)=joint_expandedTriple hk hc hb Ψ w L := by
  unfold JohnsonGenerating.triple joint_expandedTriple
  simp only [Prod.fst,Prod.snd,joint_free_left,joint_free_right]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  have h1 := concat3_left (by omega : k-b+b=k) (rfl : k+a=k+a) w.1.1 w.1.2 A
  have h2 := concat3_right (by omega : b+(k+a-c-b)=k+a-c) (by omega : c+(k+a-c)=k+a) B w.2.1 w.2.2
  have h3 := concat3_left (by omega : c+(k-c)=k) (rfl : k+a=k+a) B L A
  rw [← h1,← h2,← h3]
  rfl

/- The physical swap expectation reindexed by the four free blocks. -/
theorem joint_swap_expansion {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) :
    JohnsonGenerating.realInner (JohnsonGenerating.triple Ψ c hc) (fun w=>JohnsonGenerating.triple Ψ c hc (w.1∘JohnsonGenerating.exchange k (k+a-c) b hb (by omega),w.2)) =
      ∑ w : FermionTripleExpansion.FreeData k a c b d, ∑ L : FermionNineData.W (k-c) d,
        (joint_expandedTriple hk hc hb Ψ w L * star (joint_expandedTriple hk hc hb Ψ ((w.1.1,w.2.1),(w.1.2,w.2.2)) L)).re := by
  let e := (joint_freeEquiv k a c b d hk hc hb).prodCongr (Equiv.refl (FermionNineData.W (k-c) d))
  unfold JohnsonGenerating.realInner
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro L _
  change (star (JohnsonGenerating.triple Ψ c hc (joint_freeEquiv k a c b d hk hc hb w,L)) * JohnsonGenerating.triple Ψ c hc ((joint_freeEquiv k a c b d hk hc hb w)∘JohnsonGenerating.exchange k (k+a-c) b hb (by omega),L)).re = _
  rw [joint_free_exchange hk hc hb,joint_triple_concat hk hc hb,joint_triple_concat hk hc hb]
  simp [Complex.mul_re]

/- Exact identification of the physical swap expectation with the real
 part of the symmetric nine-word tensor FermionTensorNetwork.network. -/
theorem joint_swap_equals_network {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) :
    JohnsonGenerating.realInner (JohnsonGenerating.triple Ψ c hc) (fun w=>JohnsonGenerating.triple Ψ c hc (w.1∘JohnsonGenerating.exchange k (k+a-c) b hb (by omega),w.2)) =
      (FermionTensorNetwork.network Ψ (FermionNineData.sh k a c b) (sh_symmetric k a c b) (joint_sh_size k a c b hk hc hb)).re := by
  rw [joint_swap_expansion hk hc hb,joint_network_expanded hk hc hb Ψ ha]
  rw [← Equiv.sum_comp (FermionNineData.expandEquiv k a c b d).symm,Complex.re_sum]
  unfold joint_expandedTriple
  simp_rw [star_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,Fintype.sum_prod_type]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  simp only [joint_termNine,FermionNineData.expandEquiv,Equiv.coe_fn_symm_mk,star_mul,star_star]
  congr 1
  ring

end JointAquila
end

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open FermionTensorNetwork FermionNetworkScale FermionNineData
open private FermionTensorNetwork.lengths FermionTensorNetwork.RowSize FermionTensorNetwork.permShape FermionTensorNetwork.network from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkScale.scale from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNineData.sh from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

lemma ordered_size (h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n) :
    FermionTensorNetwork.RowSize (FermionTensorNetwork.lengths n (n-r) c b) n := by
  intro i
  fin_cases i <;> simp [FermionTensorNetwork.lengths,Fin.sum_univ_succ] <;> omega

/-- D is the nine-word contraction with off-diagonal lengths r,c,b,
extended by zero on invalid triples. Its scalar factor is independent
of the choice of a privileged group. -/
def D (Ψ : (Fin n → Fin d) → ℂ) (r c b : ℕ) : ℝ :=
  if h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n then
    (FermionNetworkScale.scale n (n-r) c b : ℝ) *
      (FermionTensorNetwork.network Ψ (FermionTensorNetwork.lengths n (n-r) c b)
        (lengths_symmetric n (n-r) c b) (ordered_size h)).re
  else 0

theorem d23 (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (r c b : ℕ) :
    D Ψ r c b = D Ψ r b c := by
  unfold D
  by_cases h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n
  · have h' : r+b ≤ n ∧ r+c ≤ n ∧ b+c ≤ n := by omega
    rw [dif_pos h,dif_pos h',scale_symm n (n-r) c b]
    have hh := network_perm Ψ ha _ (lengths_symmetric _ _ _ _) (ordered_size h) (Equiv.swap (0:Fin 3) 2)
    rw [hh.symm.trans (network_shape_congr Ψ _ _ _ (lengths_symmetric _ _ _ _) _ (ordered_size h') (lengths_flip n (n-r) c b))]
  · rw [dif_neg h,dif_neg (by omega : ¬ (r+b ≤ n ∧ r+c ≤ n ∧ b+c ≤ n))]

lemma number_swap (h : r+c ≤ n) (b : ℕ) :
    FermionNetworkScale.scale n (n-r) c b = FermionNetworkScale.scale n (n-c) r b := by
  unfold FermionNetworkScale.scale
  rw [Nat.choose_symm (by omega : r ≤ n),Nat.choose_symm (by omega : c ≤ n)]
  have e := disjoint_choose_comm n r c
  calc
    _ = (n.choose r * (n-r).choose c) * n.choose r * n.choose c * (n-r).choose b * (n-c).choose b := by ring
    _ = _ := by rw [e]; ring

theorem d12 (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (r c b : ℕ) :
    D Ψ r c b = D Ψ c r b := by
  unfold D
  by_cases h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n
  · have h' : c+r ≤ n ∧ c+b ≤ n ∧ r+b ≤ n := by omega
    rw [dif_pos h,dif_pos h',number_swap h.1]
    have e : FermionTensorNetwork.permShape (FermionTensorNetwork.lengths n (n-r) c b)
        (Equiv.swap (0:Fin 3) 1) = FermionTensorNetwork.lengths n (n-c) r b := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [FermionTensorNetwork.permShape,FermionTensorNetwork.lengths,Equiv.swap_apply_def] <;> omega
    have hh := network_perm Ψ ha _ (lengths_symmetric _ _ _ _) (ordered_size h) (Equiv.swap (0:Fin 3) 1)
    rw [hh.symm.trans (network_shape_congr Ψ _ _ _ (lengths_symmetric _ _ _ _) _ (ordered_size h') e)]
  · rw [dif_neg h,dif_neg (by omega : ¬ (c+r ≤ n ∧ c+b ≤ n ∧ r+b ≤ n))]

theorem dJoint (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (c : Fin (k+1)) (hc : c.val ≤ a) (b : Fin (k+1)) :
    D Ψ a c.val b.val = jointM Ψ c hc b := by
  have hc' : c.val ≤ k := by omega
  have hb' : b.val ≤ k := by omega
  have h : a+c.val ≤ k+a ∧ a+b.val ≤ k+a ∧ c.val+b.val ≤ k+a := by omega
  unfold D jointM
  rw [dif_pos h]
  dsimp only
  rw [joint_swap_equals_network hc hc' hb' Ψ ha]
  have hh := network_shape_congr Ψ (FermionNineData.sh k a c.val b.val)
    (FermionTensorNetwork.lengths (k+a) (k+a-a) c.val b.val)
    (sh_symmetric k a c.val b.val) (lengths_symmetric _ _ _ _)
    (joint_sh_size k a c.val b.val hc hc' hb') (ordered_size h) (by
      rw [Nat.add_sub_cancel,sh_eq])
  rw [hh,show FermionNetworkScale.scale (k+a) (k+a-a) c.val b.val =
      FermionNetworkScale.scale (k+a) k c.val b.val by rw [Nat.add_sub_cancel]]

theorem dP (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (x : ℕ) :
    D Ψ 0 0 x = D Ψ x 0 0 := by
  rw [d23 Ψ ha 0 0 x,d12 Ψ ha 0 x 0]

end JointAquila
end
end

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open FermionComplement FermionNetworkWords
open private FermionComplement.cutFlip from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkWords.concat3 from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

private abbrev Ends (a l : ℕ) := (Fin a ⊕ Fin l) ⊕ Fin a

private def turn {a l : ℕ} : Ends a l → Ends a l
  | .inl (.inl i) => .inr i
  | .inl (.inr i) => .inl (.inr i)
  | .inr i => .inl (.inl i)

private theorem turn_turn {a l : ℕ} (x : Ends a l) : turn (turn x)=x := by
  rcases x with (x|x)|x <;> rfl

private def mirror (a l : ℕ) : Equiv.Perm (Ends a l) :=
  ⟨turn,turn,turn_turn,turn_turn⟩

private lemma mirror_sign (a l : ℕ) : Equiv.Perm.sign (mirror a l)=(-1)^a := by
  classical
  let p:=mirror a l
  have hp : p^2=1 := by
    ext x
    rw [pow_two]
    exact turn_turn x
  have hcard : Fintype.card (Function.fixedPoints p)=l := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : Ends a l=>p x=x)) (by
      simp [Function.fixedPoints,Function.IsFixedPt])]
    rw [Finset.card_filter]
    simp only [Fintype.sum_sum_type]
    simp [p,mirror,turn]
  rw [Equiv.Perm.sign_of_pow_two_eq_one hp,hcard]
  have he : Fintype.card (Ends a l)=a+l+a := by simp
  rw [he,show (a+l+a-l)/2=a by omega]

lemma end_turn {l : ℕ} (h : a+l+a=n) (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (A B : Fin a → Fin d) (L : Fin l → Fin d) :
    Ψ (FermionNetworkWords.concat3 h A L B) =
      (-1:ℂ)^a * Ψ (FermionNetworkWords.concat3 h B L A) := by
  let e : Ends a l ≃ Fin n :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin a))).trans finSumFinEquiv).trans (finCongr h)
  let σ := e.permCongr (mirror a l)
  have ht : FermionNetworkWords.concat3 h A L B =
      FermionNetworkWords.concat3 h B L A ∘ σ := by
    funext i
    obtain ⟨x,rfl⟩ := e.surjective i
    have hs : σ (e x) = e (turn x) := by simp [σ,Equiv.permCongr_apply,mirror]
    rw [Function.comp_apply,hs]
    rcases x with (x|x)|x <;>
      simp [turn,e,FermionNetworkWords.concat3,Fin.append_left,Fin.append_right]
  rw [ht,ha,show Equiv.Perm.sign σ=(-1)^a by rw [show σ=e.permCongr (mirror a l) from rfl,
    Equiv.Perm.sign_permCongr,mirror_sign]]
  simp

lemma two_orders (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (I J : Fin k → Fin d) (A B : Fin a → Fin d) :
    Ψ (Fin.append J B) * Ψ (Fin.append A I ∘ finCongr (Nat.add_comm k a)) =
      Ψ (Fin.append I A) * Ψ (Fin.append B J ∘ finCongr (Nat.add_comm k a)) := by
  let σ : Equiv.Perm (Fin (k+a)) :=
    (finCongr (Nat.add_comm k a)).trans (FermionComplement.cutFlip a k)
  have h (Y : Fin k → Fin d) (C : Fin a → Fin d) :
      Ψ (Fin.append C Y ∘ finCongr (Nat.add_comm k a)) =
      (Equiv.Perm.sign σ:ℤ)*Ψ (Fin.append Y C) := by
    rw [← ha]
    have h' : Fin.append C Y = Fin.append Y C ∘ FermionComplement.cutFlip a k := by
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
        simp [Function.comp_apply,flip_left,flip_right,Fin.append_left,Fin.append_right]
    rw [h']
    rfl
  rw [h,h]
  ring

lemma empty_first {u : ℕ} (h0 : u=0) (X : Fin u → Fin d) (J : Fin k → Fin d)
    (A : Fin a → Fin d) :
    FermionNetworkWords.concat3 (by omega : u+k+a=k+a) X J A = Fin.append J A := by
  subst u
  rw [← concat3_left (by omega : 0+k=k) (rfl : k+a=k+a)]
  have h : Fin.append X J ∘ finCongr (by omega : k=0+k) = J := by
    funext i
    have hi : finCongr (by omega : k=0+k) i = Fin.natAdd 0 i := by ext; simp
    rw [Function.comp_apply,hi,Fin.append_right]
  rw [h]
  rfl

lemma empty_last {u : ℕ} (h0 : u=0) (A : Fin a → Fin d) (J : Fin k → Fin d)
    (X : Fin u → Fin d) :
    FermionNetworkWords.concat3 (by omega : a+k+u=k+a) A J X =
      Fin.append A J ∘ finCongr (Nat.add_comm k a) := by
  subst u
  have h : Fin.append J X ∘ finCongr (by omega : k=k+0) = J := by
    funext i
    have hi : finCongr (by omega : k=k+0) i = Fin.castAdd 0 i := by ext; simp
    rw [Function.comp_apply,hi,Fin.append_left]
  rw [← concat3_right (by omega : k+0=k) (by omega : a+k=k+a),h]

end JointAquila
end
end

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JohnsonGenerating
open private JohnsonGenerating.exchange JohnsonGenerating.exchangeShapePerm JohnsonGenerating.exchangeEquiv JohnsonGenerating.exchangeShapeFun JohnsonGenerating.triple JohnsonGenerating.realInner from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkScale.scale from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionTripleExpansion.FreeData from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkWords.concat3 from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

lemma triple_full_turn (h : a ≤ k) (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (w : FermionTripleExpansion.FreeData k a a k d) (L : Fin (k-a) → Fin d) :
    joint_expandedTriple (le_refl a) h (le_refl k) Ψ ((w.1.1,w.2.1),(w.1.2,w.2.2)) L =
      (-1:ℂ)^a * joint_expandedTriple (le_refl a) h (le_refl k) Ψ w L := by
  unfold joint_expandedTriple
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  dsimp only
  have x : k-k=0 := by omega
  have z : k+a-a-k=0 := by omega
  rw [empty_first x,empty_first x,empty_last z,empty_last z,
      two_orders Ψ ha w.1.2 w.2.1 A B,end_turn (by omega : a+(k-a)+a=k+a) Ψ ha A B L]
  simp only [star_mul,star_pow,star_neg,star_one]
  ring

lemma full_turn (h : a ≤ k) (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (w : Fin (k+(k+a-a)) → Fin d) (L : Fin (k-a) → Fin d) :
    JohnsonGenerating.triple Ψ a h (w ∘ JohnsonGenerating.exchange k (k+a-a) k le_rfl (by omega),L) =
      (-1:ℂ)^a * JohnsonGenerating.triple Ψ a h (w,L) := by
  obtain ⟨x,rfl⟩ := (joint_freeEquiv k a a k d le_rfl h le_rfl).surjective w
  rw [joint_free_exchange le_rfl h le_rfl,joint_triple_concat,joint_triple_concat,triple_full_turn h Ψ ha]

lemma no_turn (k m : ℕ) :
    JohnsonGenerating.exchange k m 0 (Nat.zero_le _) (Nat.zero_le _) = 1 := by
  ext i
  obtain ⟨x,rfl⟩ := (JohnsonGenerating.exchangeEquiv k m 0 (Nat.zero_le _) (Nat.zero_le _)).surjective i
  have h : JohnsonGenerating.exchangeShapeFun x=x := by
    rcases x with (x|x)|(x|x)
    · rfl
    · exact Fin.elim0 x
    · exact Fin.elim0 x
    · rfl
  simp [JohnsonGenerating.exchange,Equiv.permCongr_apply,JohnsonGenerating.exchangeShapePerm,h]

theorem parityD (h : a ≤ k) (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ) :
    D Ψ a a k = (-1:ℝ)^a * D Ψ a a 0 := by
  let c : Fin (k+1) := ⟨a,by omega⟩
  rw [show D Ψ a a k=jointM Ψ c (le_refl a) (Fin.last k) from dJoint Ψ ha c (le_refl a) (Fin.last k),
      show D Ψ a a 0=jointM Ψ c (le_refl a) 0 from dJoint Ψ ha c (le_refl a) 0]
  unfold jointM
  dsimp only [c,Fin.val_last,Fin.val_zero]
  have hs : FermionNetworkScale.scale (k+a) k a k = FermionNetworkScale.scale (k+a) k a 0 := by
    simp [FermionNetworkScale.scale]
  rw [hs,no_turn,mul_left_comm]
  congr 1
  unfold JohnsonGenerating.realInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  rw [full_turn h Ψ ha]
  simp only [Equiv.Perm.coe_one, Function.comp_id, Prod.mk.eta]
  have hr : (-1:ℂ)^a = (((-1:ℝ)^a:ℝ):ℂ) := by push_cast <;> rfl
  rw [hr,mul_left_comm,Complex.re_ofReal_mul]

end JointAquila
end
end

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JohnsonGenerating
open private JohnsonGenerating.baseVertex JohnsonGenerating.triple JohnsonGenerating.realInner JohnsonGenerating.lastEmbed from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

theorem firstD (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2=1) :
    D Ψ a 0 0 = ((k+a).choose k:ℝ)^2 * purity Ψ := by
  obtain ⟨u,_,ht,hj⟩ := jointWeights Ψ ha 0 (Nat.zero_le a)
  have hp : ((k+a).choose k:ℝ)^2*purity Ψ=∑ i,u i := by
    apply first_row_total Ψ hn u
    intro b
    have h := ht b
    have he : ((k+a).choose k:ℝ)^2*(k.choose (0:Fin (k+1)).val:ℝ)*
        ((k+a).choose (0:Fin (k+1)).val:ℝ)=((k+a).choose k:ℝ)^2 := by simp
    rw [he] at h
    exact h
  rw [show D Ψ a 0 0=jointM Ψ 0 (Nat.zero_le a) 0 from dJoint Ψ ha 0 (Nat.zero_le a) 0,hj,hp]
  simp [V_zero]

lemma pure_whole (Ψ : (Fin (n+0) → Fin d) → ℂ)
    (hn : ∑ f, ‖Ψ f‖^2=1) : purity (k:=n) (R:=0) Ψ=1 := by
  have he (A : Fin n → Fin d) (B : Fin 0 → Fin d) : Fin.append A B=A := by
    funext i
    have hi : (i : Fin (n+0)) = Fin.castAdd 0 i := by ext; rfl
    exact (congrArg (Fin.append A B) hi).trans (Fin.append_left _ _ _)
  unfold purity rdm
  simp only [Fintype.sum_unique,he,norm_mul,norm_star,mul_pow,← Finset.mul_sum]
  change (∑ i : Fin n → Fin d, ‖Ψ i‖^2 * ∑ j : Fin n → Fin d, ‖Ψ j‖^2) = 1
  have hn' : (∑ i : Fin n → Fin d, ‖Ψ i‖^2) = 1 := hn
  simp [hn']

theorem normD (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2=1) : D Ψ 0 0 0=1 := by
  have h:=firstD (k:=n) (a:=0) Ψ ha hn
  rw [pure_whole Ψ hn] at h
  simpa using h

/-- Expansion in the common tensor, including a tangent inequality at
the terminal row. Here u includes the full nine-word scalar factor. -/
theorem rowWeights (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2=1) (c : Fin (k+1)) (hc : c.val ≤ a) :
    ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
      (∀ b : Fin (k+1), D Ψ a c.val b.val=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) ∧
      (c.val=k → 2*D Ψ a 0 0 - ((k+a).choose a : ℝ) ≤ u (Fin.last k)) := by
  obtain ⟨u,hu,ht,hj⟩ := jointWeights Ψ ha c hc
  refine ⟨u,hu,fun b => (dJoint Ψ ha c hc b).trans (hj b),?_⟩
  intro h
  have hlast : c=Fin.last k := Fin.ext h
  subst c
  let C : ℝ := ((k+a).choose k : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  let c := Fin.last k
  let base:=JohnsonGenerating.baseVertex k (k+a-c.val)
  let F:=JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
  let ψ := JohnsonGenerating.lastEmbed Ψ
  have huLast := last_weight_from_overlap (k:=k) (a:=a) c hc base F ψ
    (lastEmbed_antisymmetric Ψ ha) (lastEmbed_norm Ψ hn) (C^3) (by positivity) u (by
      intro b
      have hb:=ht b
      have he : ((k+a).choose k:ℝ)^2*(k.choose (Fin.last k).val:ℝ)*
          ((k+a).choose (Fin.last k).val:ℝ)=C^3 := by simp [C,pow_succ,mul_assoc]
      rw [he] at hb
      exact hb)
  change C^3*(JohnsonGenerating.realInner (JohnsonGenerating.lastEmbed Ψ)
    (JohnsonGenerating.triple Ψ k (le_refl k)))^2 ≤ u (Fin.last k) at huLast
  rw [lastEmbed_overlap] at huLast
  rw [firstD Ψ ha hn,← Nat.choose_symm_add]
  change 2*(C^2*purity Ψ)-C ≤ _
  apply le_trans _ huLast
  nlinarith only [mul_nonneg hC (sq_nonneg (C*purity Ψ-1))]

end JointAquila
end
end

namespace JointCode

def fac : ℕ → ℕ
  | 0 => 1
  | q+1 => fac q * (q+1)

def bin (q s : ℕ) : ℕ :=
  if q < s then 0 else fac q / (fac s * fac (q-s))

def total : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | q+1, f => total q f + f q

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | q+1, f => (every q f && f q)

def unpack (width bits b : ℕ) : ℤ :=
  (((bits >>> (width*b)) % (1 <<< width) : ℕ) : ℤ) - ((1 <<< (width-1) : ℕ) : ℤ)

def weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  total (i+1) fun j =>
    ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
      total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)

def test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
  every (m+1) fun i =>
    if x=y ∧ i%2 ≠ x%2 then true
    else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ weight m (y-x) i g)

abbrev Payload := ℕ → ℕ → ℕ × ℕ

def line (P : Payload) (y x : ℕ) (b : ℕ) : ℤ :=
  if (P y x).1 = 0 then 0 else unpack (P y x).1 (P y x).2 b

def entry (n : ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
  if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then line P y x b else 0

def charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ :=
  if n ≤ y+y then T y else 0

def origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
  (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))

def baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
  (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)

def excess (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
  entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)

def orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
  G x y z + G y x z + G y z x + G z y x + G z x y + G x z y

def lane (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (y : ℕ) : Bool :=
  (every (min y (n-y)+1) fun x => test (n-y) y x (line P y x) (charge n T y)) &&
  (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))

end JointCode

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JointCode Finset
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

lemma fac_eq (n : ℕ) : fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ,Nat.mul_comm]

lemma bin_eq (n j : ℕ) : bin n j=n.choose j := by
  unfold bin
  split
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  rw [fac_eq,fac_eq,fac_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

lemma total_eq (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i ∈ range n,f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

lemma every_ok {m : ℕ} {f : ℕ → Bool} (h : every m f=true) (i : ℕ) (hi : i < m) :
    f i=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|g
    · exact ih h.1 g
    · exact g.symm ▸ h.2

lemma move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
    (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
      ∑ b ∈ range (m+1), if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0 := by
  let f (b : ℕ) := if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0
  have e : (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
      ∑ b ∈ (range (m-i+1)).image (fun t => j+t), f b := by
    rw [sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he)]
    simp [f]
  rw [e]
  apply sum_subset
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    have := mem_range.mp ht
    exact mem_range.mpr (by omega)
  · intro b hb hn
    by_cases h : j ≤ b
    · have hlt : m-i < b-j := by
        by_contra e'
        exact hn (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
      simp [f,h,Nat.choose_eq_zero_of_lt hlt]
    simp [f,h]

/-- Compute all coefficients with two short one-dimensional sums. -/
lemma weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
    weight m (y-x.val) i.val g =
      ∑ b : Fin (m+1),g b.val * AquilaGeneral.V m y x i b := by
  unfold weight AquilaGeneral.V
  simp_rw [total_eq,bin_eq,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  let C (j : ℕ) := (-1:ℤ)^j * (i.val.choose j:ℤ) * ((y-x.val+i.val).choose j:ℤ)
  let f (j b : ℕ) := g b * (if j ≤ b then C j * ((m-i.val).choose (b-j):ℤ) else 0)
  change _ = ∑ j : Fin (m+1),∑ b : Fin (m+1),f j.val b.val
  have hf (j : ℕ) : (∑ b : Fin (m+1),f j b.val) = ∑ b ∈ range (m+1),f j b :=
    Fin.sum_univ_eq_sum_range (f j) (m+1)
  simp_rw [hf]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ b ∈ range (m+1),f j b)]
  trans ∑ j ∈ range (i.val+1),∑ b ∈ range (m+1),f j b
  · apply sum_congr rfl
    intro j hj
    have hji : j ≤ i.val := by have := mem_range.mp hj; omega
    rw [← Finset.mul_sum,move_sum hji (by omega : i.val ≤ m) g,Finset.mul_sum]
    apply sum_congr rfl
    intro b hb
    dsimp [f,C]
    split <;> ring
  · apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hlt : i.val < j := by simp at hj; omega
    simp [f,C,Nat.choose_eq_zero_of_lt hlt]

theorem v_end (m y : ℕ) (x i : Fin (m+1)) (h : y=x.val) :
    AquilaGeneral.V m y x i (Fin.last m) = (-1:ℤ)^i.val := by
  unfold AquilaGeneral.V
  rw [sum_eq_single i]
  · simp [h,show i.val ≤ m by omega]
  · intro j _ hn
    have : j.val ≠ i.val := fun e => hn (Fin.ext e)
    rcases lt_or_gt_of_ne this with hl|hl
    · have e : m-i.val < m-j.val := by omega
      simp [Nat.choose_eq_zero_of_lt e]
    · simp [Nat.choose_eq_zero_of_lt hl]
  · simp

end JointAquila
end
end

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JohnsonGenerating JointCode Finset
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

lemma parity_pow (q : ℕ) : (-1:ℝ)^q = if q%2=0 then 1 else -1 := by
  rw [show q=q%2+2*(q/2) from (Nat.mod_add_div q 2).symm,pow_add,pow_mul,
    Nat.mod_add_div]
  have h : q%2=0 ∨ q%2=1 := by omega
  rcases h with h|h <;> simp [h]

lemma parity_mass {m y : ℕ} (Ψ : (Fin (m+y) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (x : Fin (m+1)) (u : Fin (m+1) → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hw : ∀ b : Fin (m+1), D Ψ y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ))
    (i : Fin (m+1)) (h : x.val=y ∧ i.val%2 ≠ x.val%2) : u i=0 := by
  have hy : y ≤ m := by omega
  have hp : D Ψ y x.val (Fin.last m).val=(-1:ℝ)^y * D Ψ y x.val (0 : Fin (m+1)).val := by
    rw [h.1]
    exact parityD hy Ψ ha
  rw [hw,hw] at hp
  simp only [V_zero,Int.cast_one,mul_one,v_end m y x _ h.1.symm,
    Int.cast_pow,Int.cast_neg] at hp
  have zero : ∑ t, u t * (1-(-1:ℝ)^y*(-1:ℝ)^t.val) = 0 := by
    simp_rw [mul_sub,mul_one,show ∀ t, u t*((-1:ℝ)^y*(-1:ℝ)^t.val)=
      (-1:ℝ)^y*(u t*(-1:ℝ)^t.val) from fun _=>by ring]
    rw [sum_sub_distrib,← Finset.mul_sum,hp]
    rw [parity_pow]
    split <;> ring
  have hn (t : Fin (m+1)) (_ : t ∈ univ) :
      0 ≤ u t*(1-(-1:ℝ)^y*(-1:ℝ)^t.val) := by
    apply mul_nonneg (hu _)
    rw [parity_pow,parity_pow]
    split <;> split <;> norm_num
  have eq := (Finset.sum_eq_zero_iff_of_nonneg hn).mp zero i (mem_univ _)
  rw [parity_pow,parity_pow] at eq
  split at eq <;> split at eq <;> first | omega | linarith

theorem local_bound {m y : ℕ} (Ψ : (Fin (m+y) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (hn : ∑ f, ‖Ψ f‖^2=1) (x : Fin (m+1)) (hx : x.val ≤ y)
    (g : ℕ → ℤ) (T : ℕ) (ok : test m y x.val g T=true) :
    (if x.val=m then (T:ℝ) * (2*D Ψ y 0 0 - ((m+y).choose y:ℝ)) else 0) ≤
      ∑ b ∈ range (m+1),(g b:ℝ)*D Ψ y x.val b := by
  obtain ⟨u,hu,hw,hlast⟩ := rowWeights Ψ ha hn x hx
  let W (i : Fin (m+1)) : ℤ := weight m (y-x.val) i.val g
  let Q (i : Fin (m+1)) : ℝ := if x.val=m ∧ i=Fin.last m then T else 0
  have h1 (i : Fin (m+1)) : u i * Q i ≤ u i * (W i:ℝ) := by
    by_cases e : x.val=y ∧ i.val%2 ≠ x.val%2
    · rw [parity_mass Ψ ha x u hu hw i e]
      simp
    apply mul_le_mul_of_nonneg_left _ (hu i)
    obtain h := every_ok ok i.val i.isLt
    rw [if_neg e,decide_eq_true_eq] at h
    dsimp [W,Q]
    by_cases he : x.val=m ∧ i=Fin.last m
    · have h' : x.val=m ∧ i.val=m := ⟨he.1,congrArg Fin.val he.2⟩
      rw [if_pos he]
      rw [if_pos h'] at h
      exact_mod_cast h
    · have h' : ¬ (x.val=m ∧ i.val=m) := fun hh => he ⟨hh.1,Fin.ext hh.2⟩
      rw [if_neg he]
      rw [if_neg h'] at h
      exact_mod_cast h
  have h2 : (∑ i,u i*Q i) ≤ ∑ i,u i*(W i:ℝ) := sum_le_sum fun i _=>h1 i
  refine le_trans ?_ (h2.trans_eq ?_)
  · by_cases e : x.val=m
    · simp only [Q, e, true_and, if_true, mul_ite, mul_zero, sum_ite_eq',mem_univ]
      rw [mul_comm (u _)]
      exact mul_le_mul_of_nonneg_left (hlast e) (by positivity)
    · simp [Q,e]
  · rw [← Fin.sum_univ_eq_sum_range (fun b => (g b:ℝ)*D Ψ y x.val b)]
    simp_rw [hw,W,weight_eq,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro i _
    ring

end JointAquila
end
end

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset JointCode

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

def Mass (Ψ : (Fin n → Fin d) → ℂ) (F : ℕ → ℕ → ℕ → ℤ) : ℝ :=
  ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ b ∈ range (n+1),
    (F x y b:ℝ)*D Ψ x y b

def Reward (Ψ : (Fin n → Fin d) → ℂ) (T : ℕ → ℕ) : ℝ :=
  ∑ y ∈ range (n+1), (charge n T y:ℝ)*(2*D Ψ y 0 0 - (n.choose y:ℝ))

theorem one_line {x y S : ℕ} (T : ℕ → ℕ) (P : Payload)
    (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (hy : y ≤ n) (h : lane n k S T P y=true) :
    (if x=n-y then (charge n T y:ℝ)*(2*D Ψ y 0 0 - (n.choose y:ℝ)) else 0) ≤
      ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D Ψ x y b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hy
  rw [Nat.add_sub_cancel]
  by_cases v : x ≤ y ∧ x ≤ m
  · have ok : test m y x (line P y x) (charge (m+y) T y)=true := by
      unfold lane at h
      rw [Nat.add_sub_cancel,Bool.and_eq_true] at h
      exact every_ok h.1 x (by omega)
    have hl := local_bound Ψ ha hn (⟨x,by omega⟩ : Fin (m+1)) v.1 (line P y x)
      (charge (m+y) T y) ok
    refine hl.trans_eq ?_
    calc
      _ = ∑ b ∈ range (m+1),(entry (m+y) P x y b:ℝ)*D Ψ x y b := by
        apply sum_congr rfl
        intro b hb
        have := mem_range.mp hb
        rw [entry,if_pos (by omega : x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y),d12 Ψ ha y x b]
      _ = _ := by
        apply sum_subset (range_mono (by omega))
        intro b _ hb
        simp only [mem_range] at hb
        rw [entry,if_neg (by omega : ¬ (x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y))]
        simp
  · have he (b : ℕ) : entry (m+y) P x y b=0 := by
      exact if_neg (by omega)
    simp only [he,Int.cast_zero,zero_mul,sum_const_zero]
    split
    · rw [charge,if_neg (by omega)]
      simp
    exact le_rfl

theorem mass_lower {S : ℕ} (T : ℕ → ℕ) (P : Payload)
    (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (h : ∀ y : Fin (n+1), lane n k S T P y.val=true) :
    Reward Ψ T ≤ Mass Ψ (entry n P) := by
  unfold Mass Reward
  rw [sum_comm (f:=fun x y => ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D Ψ x y b)]
  apply sum_le_sum
  intro y hy
  have hy' := mem_range.mp hy
  have hl := sum_le_sum (s:=range (n+1)) (fun x _ =>
    one_line (x:=x) T P Ψ ha hn (Nat.le_of_lt_succ hy') (h ⟨y,hy'⟩))
  have mem : n-y ∈ range (n+1) := mem_range.mpr (by omega)
  simpa only [sum_ite_eq',mem,if_true] using hl

end JointAquila
end
end

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JointCode Finset

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

private abbrev Cube := ℕ → ℕ → ℕ → ℤ

private def s12 (G : Cube) : Cube := fun x y b => G y x b
private def s23 (G : Cube) : Cube := fun x y b => G x b y

theorem mass_add (Ψ : (Fin n → Fin d) → ℂ) (F G : Cube) :
    Mass Ψ (F+G) = Mass Ψ F+Mass Ψ G := by
  simp only [Mass,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

theorem mass12 (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (G : Cube) :
    Mass Ψ (s12 G)=Mass Ψ G := by
  unfold Mass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro b _
  rw [d12 Ψ ha y x b]
  rfl

theorem mass23 (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (G : Cube) :
    Mass Ψ (s23 G)=Mass Ψ G := by
  unfold Mass
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro b _
  rw [d23 Ψ ha x b y]
  rfl

theorem mass_orbit (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (G : Cube) :
    Mass Ψ (orbit G)=6*Mass Ψ G := by
  change Mass Ψ (G+s12 G+s12 (s23 G)+s12 (s23 (s12 G))+s23 (s12 G)+s23 G) = _
  simp only [mass_add,mass12 Ψ ha,mass23 Ψ ha]
  ring

lemma orbit_sorted {x y z S : ℕ} (T : ℕ → ℕ) (P : Payload)
    (h : ∀ t : Fin (n+1), lane n k S T P t.val=true)
    (hxy : x ≤ y) (hyz : y ≤ z) (hzn : y+z ≤ n) :
    orbit (excess n k S T P) x y z = 0 := by
  have ok := h ⟨z,by omega⟩
  unfold lane at ok
  rw [Bool.and_eq_true] at ok
  have h1 := every_ok ok.2 y (by simp;omega)
  exact of_decide_eq_true (every_ok h1 x (by omega))

lemma orbit_valid {x y z S : ℕ} (T : ℕ → ℕ) (P : Payload)
    (h : ∀ t : Fin (n+1), lane n k S T P t.val=true)
    (h1 : x+y ≤ n) (h2 : y+z ≤ n) (h3 : z+x ≤ n) :
    orbit (excess n k S T P) x y z = 0 := by
  have h12 (a b c : ℕ) : orbit (excess n k S T P) a b c = orbit (excess n k S T P) b a c := by
    unfold orbit; ring
  have h23 (a b c : ℕ) : orbit (excess n k S T P) a b c = orbit (excess n k S T P) a c b := by
    unfold orbit; ring
  rcases le_total x y with ha|ha
  · rcases le_total y z with hb|hb
    · exact orbit_sorted T P h ha hb h2
    rw [h23 x y z]
    rcases le_total x z with hc|hc
    · exact orbit_sorted T P h hc hb (by omega)
    rw [h12 x z y]
    exact orbit_sorted T P h hc ha (by omega)
  rw [h12 x y z]
  rcases le_total x z with hb|hb
  · exact orbit_sorted T P h ha hb (by omega)
  rw [h23 y x z]
  rcases le_total y z with hc|hc
  · exact orbit_sorted T P h hc hb h3
  rw [h12 y z x]
  exact orbit_sorted T P h hc ha (by omega)

theorem mass_excess {S : ℕ} (T : ℕ → ℕ) (P : Payload)
    (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (h : ∀ t : Fin (n+1), lane n k S T P t.val=true) :
    Mass Ψ (excess n k S T P)=0 := by
  have hz : Mass Ψ (orbit (excess n k S T P)) = 0 := by
    unfold Mass
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    apply sum_eq_zero
    intro z _
    by_cases hv : x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n
    · rw [orbit_valid T P h hv.1 hv.2.2 (by omega),Int.cast_zero,zero_mul]
    rw [D,dif_neg hv,mul_zero]
  rw [mass_orbit Ψ ha] at hz
  linarith only [hz]

end JointAquila
end
end

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JointCode Finset

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

def Principal (n k S : ℕ) (T : ℕ → ℕ) (x y b : ℕ) : ℤ :=
  if x=0 ∧ y=0 then baseline n k S T b else 0

lemma mass_principal (k S : ℕ) (T : ℕ → ℕ) (hk : k ≤ n)
    (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    Mass Ψ (Principal n k S T) =
      Reward Ψ T + (S:ℝ) * ((n.choose k:ℝ) - D Ψ k 0 0) := by
  have z : 0 ∈ range (n+1) := by simp
  have mk : k ∈ range (n+1) := mem_range.mpr (by omega)
  have hs : Mass Ψ (Principal n k S T) =
      ∑ b ∈ range (n+1), (baseline n k S T b:ℝ)*D Ψ 0 0 b := by
    unfold Mass
    rw [sum_eq_single_of_mem 0 z]
    · rw [sum_eq_single_of_mem 0 z]
      · simp [Principal]
      · intro y _ hy
        simp [Principal,hy]
    · intro x _ hx
      simp [Principal,hx]
  rw [hs]
  simp only [baseline,Int.cast_add,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_natCast,
    Int.cast_mul,Int.cast_ofNat,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_sub_distrib,sum_ite_eq',z,mk,if_true,normD Ψ ha hn,mul_one,dP Ψ ha]
  simp only [origin,total_eq,bin_eq,Int.cast_sub,Int.cast_mul,Int.cast_sum,Int.cast_natCast,
    Reward,mul_sub,sum_sub_distrib,← mul_assoc]
  have aux (y : ℕ) : (2:ℝ) * (charge n T y:ℝ) = (charge n T y:ℝ) * 2 := mul_comm _ _
  simp_rw [aux]
  ring

/-- A dimension-free finite linear certificate for the requested cut. -/
theorem from_lanes {S : ℕ} (T : ℕ → ℕ) (P : Payload) (hS : 0 < S)
    (Ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (h : ∀ y : Fin (k+k+1), lane (k+k) k S T P y.val=true) :
    ((k+k).choose k:ℝ) ^ 2 * purity Ψ ≤ ((k+k).choose k:ℝ) := by
  have hp := mass_excess T P Ψ ha h
  have hl := mass_lower T P Ψ ha hn h
  have hu : entry (k+k) P = excess (k+k) k S T P + Principal (k+k) k S T := by
    funext x y b
    simp [excess,Principal]
  rw [hu,mass_add,hp,zero_add,mass_principal k S T (by omega) Ψ ha hn] at hl
  have hpos : 0 < (S:ℝ) := by exact_mod_cast hS
  have hmain : D Ψ k 0 0 ≤ ((k+k).choose k:ℝ) := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hl]
  rw [firstD Ψ ha hn] at hmain
  exact hmain

theorem middle {S : ℕ} (T : ℕ → ℕ) (P : Payload) (hS : 0 < S)
    (Ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (h : ∀ y : Fin (k+k+1), lane (k+k) k S T P y.val=true) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  have hC : 0 < ((k+k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  have hmain := from_lanes T P hS Ψ ha hn h
  apply (le_div_iff₀ hC).mpr
  apply le_of_mul_le_mul_left _ hC
  nlinarith only [hmain]

end JointAquila
end
end

namespace Joint32
open JointCode

def S : ℕ := 43758652392000000000000

def T (u : ℕ) : ℕ :=
  if u=16 then 30786159817296981770400 else
  if u=24 then 249197445490431100572000 else
  if u=25 then 88991144278569808329600 else
  if u=26 then 1794102036939053075052000 else
  if u=27 then 1149806800043298551044800 else
  if u=28 then 28635900929978609612217600 else
  if u=29 then 515331624375578428236000 else
  if u=30 then 989745088421913543083145600 else
  if u=31 then 39570356491406282362111200 else
  0

def p0 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (102, 92456065788258799811008368508212860227103511820277096394463540524490572564553424755100013668598788962883501757716703907033103953719813739332179887471390458541056184816613679082779630701731155122787265539191905186810340375153470145539033643337671102343686315439945997421231069597585240860323908633178381853545496921706639061508696985256858480493555962415392401275670832818762711575493337897150799975704788570544273726267226391113464701649475261154600306180500922738225236283293615124986567986292384233430462700947904792343988539635989471816806445189487347314063416480636652490172706876398949647837328424297743596109794767892129851800100413625678331972529432270889296386914306855441143203374008461224218806946663533822219120395429879460612072988836767909234170886054838761467285876700546755093637693634949127382617038885019150053045109251970021495227859794663098758589487030193845231528829547164892520463133160861202670594000597319605104995977961697188372390260076827004116279520106380463547184406881951905508806592) else
  (0,0)

def p1 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (96, 2903005062920923647152149186270253948644280488895081195915948845566842266410084328977702542915461109699851602027758885921206558894208338447861369551467017663509814574156476020039037667258688534407325147168169822798531856046397747377554130182674253460234971010416884380680618363399509507623406594420142518786095512496122272293805208390698011793693266869810918873498654015421031531989325567077371597308447664497480178660272215763381242977040851259783713155700575191528696388006445575983134666119202071885306248622075920257530730393598900921776954059699846051378691721476397811713391138189793332753507122672560169377666110515593202534951390093041752594951623043004861183410153742885580660442754233488095893063602436948698840449254350434440292972370421252436114607833950089552152140872869336306022749005272818794905249905001307701791002938539898493651468216801131122892070014418951617952262770343766355234892071614930279629880256) else
  if u=1 then (91, 1986229462732301301745812013260171116435715644221342627730027894024484896483289344543931873429856340249297977897027732818999888653849239217606418677705182901210517676931166108579655055677507408190486995216290467362812618190858333506374349942632225229768001709649693942110178966744880380728952431692098832906800483761987796859540172253189554160354213888207125554649675524773691116849268809463339453321148113814227574400832281854121099140446600712735566740602547191893388369615763276919428497646207526611489078045640790266238916794718908561692768603979255155613466005094255923644344702768045617226899607377791145531055683611776596889478277518202634929003717132770943928253840219751454382396278666636464762724042927015316543608235791326903732886118619238813973402797560678033874948098155836014653797291617589846965992528986247888328347535242943857273249233540360385908702945574365) else
  (0,0)

def p2 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (93, 3615129639406403681724030052025847019617702379481663268888912095915937482771551788693348993573057307440484774879230687744384298163783077889454344134225138107463163884700895949578193912476050399941823408216603666957606437889338068092809635459191890124123490254492525042285256806077917273993215015146850334050404293211245035268971096166700533920831947595497096696297484488716874659760296980914246800475048600818699615208331309528984237813975553045295452328661040776740104726599196489840009912379282606931342364764903246485840982263257524812426947440970189006534248649460668974733113921236533041342442485582551636163053667907146177801835321938085020076105620824416794690336111850507982179488839090244621033788960775832274800455693838775730669804231938029721897916471493032733007339440373583736946807278485893087424626858218570414619971240198158368055166528207461551705792) else
  if u=1 then (85, 8718763303280862341617398958698735711920652461087054912774633257568444929804846675677782403513025929812742773991593341734786553111849203829376256844480183276748501653232405085612492891951062577023577066610399793713531988774271457100152074577579202073667154197250463461455997487193022050880176571855260374395359209520626152738622778036613537855626181728880410521443629960747262129026485477445688395017271561616464011185112840500491147864700927735298828694028876373119693945278063845670337533620605345225709095374606992577798845670199501479963640249687590697112626180308421090553576227188247176168887605753085247262801701727346440060261924287328740454677197726808798886817471827609196437719427601029117003390965818116839535778768508443970441643882900777083323857636849027790278830223512744187962) else
  if u=2 then (84, 6094892384261225216931675922094254844179894010374298006499357857619050879155590497845795456892851550860923241948285713769870189636802287795141331521703641651608281886069732257327667025103264847292405648840931309183004943481365262765332406801647057287417640699181276959906964281166896556604915886422183058468376153733881986050453780626820023910265308164164834546847040357328566266040534173593254702065275165506323307851497475317320174857938445206553445594031278565612547698480072999618250972970632156404127890261554008077335964322135113022475681701027034007285844604669880178476430174421104988075027237089033451266940743863434524437795038907540789126215706930066606154026758034930209697969666581495886089712572516198783064270178334643160988794660438216967361757400244029380740305612848) else
  (0,0)

def p3 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (88, 261141406087785912827199225227750859828386954637846827186532907221435284147325954866130287166813007172282002034011841058884501188684041593375868838217475287176081134487766026372777193413340680183338152232456439741264711531081523551532724647996511484633986626416374287055132797682288752012560157619052584394360609733797272918720241078384055126064593332194299881222356378168069338370368411094044040938984608201420387164955240497244032056927041548578032594284347711868617983118384340287297600292754457539581169525281881827751882987819396631188728150201076198788457323185230475864389869348841715794193808677447564090426651788971600975355234863315952351289706049730412057835237280602483349102911183755824247248342874962760781718339337187060054519688440840692274689728481896943514533159595941481862720) else
  if u=1 then (84, 198517069065195550033306345256462635590499282835171396708608587892117367800921107426403936711761651664687020103360465220715714414658384883698460812547040245340887612401031081677931398105392525809672675060892336597545507559718041666529871971775801181537464737515961564294784514029427772940839176384957449580453284236124823576300817917105418107111625324646210937121059104606664627175034914229755661006007939908547286855429539006982437434774883143608264024255840240512034841356509443109382248362651284076932034178041591867506577044951495891886988327874934042143378916074465380477483495471520251645944528204714223562308601001233752288417212214027852789988787766939594741020616883008045149013054249054731503714645985404544635984260130552660091648616226881450588285) else
  if u=2 then (77, 121258883209309664484030107719414827603050840893987142222522568852654207829651159178370459885655392262428946971414789607530254505851132018851817911475125768406425125583097515946271833574380289974575559309817368837468513048705897197832462095070017497995160487132220426373257912265153257988089519042404841057295838383861004899350747721025649025241798847727618042842776360360321612439405210015246699189170606773752792146921832484249687737510494436651582100761430341458140969417250404507798072043623729227805913163197860513495937289471823564693062752286575974854343370644315010741031313326751603540857617646877117917524655236702550874336169415053409360057305296683804793179622427574020144345061234043) else
  if u=3 then (75, 97465304716047453774735730618895266520706531204013737093919707935435271691885635351085414116646999738173561376487549651124016972108597919371863416400298868623938630325372661561381411566487650582942661209823924837315466820899266491495826187100285825392282277202913058942113567455881267354468468038962008412292783311278939706901575211714389374865239287317160652679897372075049666301425680308517163787685956070079060202147590342227703137379231979256996357800377911306553659556105691550966671054922346762597293882559787038321115381505294820205060634057812754036152198814876804393988760692554565984682200348715455357756720353682510923545414279397914816124651851375498323943828814631) else
  (0,0)

def p4 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (87, 1572689540967119481683634732815293612725237143198428952850398048805355256968585723623414844691639730480901016578672587317981653126561447232705261363189025507572191435797327002939764590811964408900027998243230712227117830269145376510047421157080748526250965562427939748892943581552287307639908967762293917789254488488745668758742589682742730699618452204200326951480536080917546900262100702698516394764718131698077052936430550752313153774487815393851466118427521663262140217474250150552264923075090730919956997585367853346291046861396320851996218127112500594465962179482800132731580545785231726033753137884112058970316072112411315150447180658270999061824504940787025853788157170327239673236943474402586439577853997649977105751066664474076179509203418523097197664) else
  if u=1 then (80, 125215700059601035641129372017141743039950885008466590144406380242001579491845626865613027338026395362293413389917215333699560032432387648012246197294009483623062056673451716783287343939604117366987802156368407661113668016095298408249639541103545318284449296294623443229089653987238673224854320258971766568179568207087564376708275639461737895409468731324520282935688372933741725019994908316681356909349452919326093195955191793786173147275643302048573538159500191791296362701347551603916508671532391788893725933843695475953442881665738377643004500120705704076717928944323793040044314876871304538011605204194241109170662102250633418341799365354478621599141231375085531718318604606653979668420111005262) else
  if u=2 then (74, 5080480120401411377439674027354147369541881529369728519204279961826098753252245391155838060775487326519678958850352296133327486574787412997468691993077047959953986973119370445006768035584976667795584347803323283109543091589276831261159731794183322192174122532523678425194890683169473259260918125772189592849684415866483012396810071436201210629000045941170302749250832379685710174700376108770076993347309186974432880549583833408566726076417683917147374561671693755947165461803271229237882763988717938168725224653001814376840101023127830757211720921817464815009677341943972855494175357053596718965118791863109729217660565997509139776359627976693342) else
  if u=3 then (73, 9978617628372534558806639606351891445040383088189973575968579445594040730011384944666987594479219123466052953747340164832936053471353000792438582453993043230633887328744268017039489462525891180808229347747823819643712401418199978375093300403014297242068526295437410280776196306597600441842492060935557318939913650305508245836061854464628381781916410361969979522592611375712405458821870812880451876617755106924985762106710999366270422856117830339101039260813889618161855466864449666244695580587236593278990006993459335045319167915711177128722983220519941171901427739446098745749040612241671577389353490959802493199044500267360798613373761) else
  if u=4 then (72, 30596871955240470774122516619689471084528934563010928586885433561801936964207892879987080314192492756475597667973475864052376610411036572249827149977908062621574032448645252947269195186657470758831328809527371719460382063665704608087235874204248150352853373855915898142296213573305380821378333890953970458774833848145382074326486656663256883356876281811756342095892756533376817649782762405414688382953836554059415256300583722380257287292071098006414490399490246000848220361539377952944235912287680357653902301631086976644198136358262900341668701357354013616960787654125205021092124867736123488333619480168743183544026929257558852) else
  (0,0)

def p5 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (81, 27185663482796558549118470755062903267151531813183208661538038277971616834218376362811669618136543383898717581699659368966898908642581837069741181538554538522139118346504160751271779354772321342082782616836284809147219126459124215070910231800362449857322418137328073767593520207490532065051579723010382910029536532966213170931358881257423460423377284480313790180277926131237821312003178810115729971882022404309822245774666887006889865775326524268138153890650858947740451110830846362013451659707978992417225701716823401020466608372252467624015018367433945229821988419800252369615982172727476785045571393653767872122001448217994696509469008451019272560683909113218050180432661200518080) else
  if u=1 then (76, 19432258504402357363287564663974194320017168563943311313835473019988894075012727747748642154498208371514565193630189602410112145626976690648739741730886173154588204826295787904857833017604788322722808454050575321312319248860817261311741355754118918220065383772156412837871734792015118872732903994079001817832748490711062600762251715051749150380401412231783478550803888718637488130173745789979844034480476008585188333048650572939710412383305475358931034678191472888203063320160976395986265499737397403389545352515065360161177396802926066380052056434897899947876418871135139319620046446531559126810626393300663715080794191654382953071761019969) else
  if u=2 then (73, 1000987995260771780480047734152621551029143811379428149865584375402906763647415455099493662618010872930025266401570900557187099652404481169341115434982088471065179137579190037637320577837079122549888360702535221725718307025870689302579533916692631776659253250943805216712998204787480557247179153679241267885360606850038946377080972849414839618204337351430866892319516469121659935990016685707604358019449935902130537580375577978879973361678732609866423246696671476230990287863265059374914266027882091598775095421556629119127164210420896088788328391539846950220285488414813245619263466827645141989830131061990690247940) else
  if u=3 then (68, 760695560184345193609018387761465586484175484270593566379157819430380803925577958800598289041593227031421728793162895185994772555929510120485275505478456405235840191930592742334622175853084501190973304475639382103527426908405340116336268917426846147359794900807242335789043490717751645677155224954990779094104639157438342220895033899869876099289802361924321040617374078221803877915128406874821669110968659393991617110390150979384577738120889160044358589591657491599570224315097570102914541024824433543452741779922552215602441195722941984548031208847301060615319565510446959) else
  if u=4 then (63, 507431987188959672743640047959339401229872666495723874972214743989108957599711326025261868162714386663879031431730415535867231869093136289633455280383112573416160461086968543910080419996775058879342348151299771168177095998347764867805982648833459593841962139903579439159800885047019361231260612666960856697200668971346093925373029310705115081988077751421190379195557936765488836946085894445012255844744846935925276493280629136123595208040760017417557864421515817657944389367294422757213447033099736009120972522929872480812095880340) else
  if u=5 then (63, 255613364361184013796667894605500969413503005309612957991446522314278600385637233154160442912086677608261750411552723861212235020863473321819320485540945352375290054812522571603130304267789040932013962611898858166449473254757647548779093838314493757271897752289740365155553994657416704504075522775572207113266655861242013254707572259985922625318910742915832866202391297544098553976868378443315778387416383278372691058269923156498050766127921940766367324526171945374995998831267620386105094652592132670447849968257994304734423239630) else
  (0,0)

def p6 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (82, 1511108280773670314474783899391859730154299566908716908257466292081554391448386711111603796495852203718704678233873118503763561436475517480829371461759724603924902948181850747471443576853104896009638889314051524853130695322337866841946980774243707445697289742683222416886559195722492970296363555167845820097115151955998839969161829985302292905742092793437740758085484726849322415112143884337063998060821583707319730151284911670048469010474116339814818605048029114889423677561433822469282904275487155563527424485654049571737967383730509353233784774123117684793601041801590964449538594636598765006879056994297079732771533807080708476923783866046224101223408269092695072) else
  if u=1 then (76, 258662458711978982578620310517542129219972571260234678231527043871727951155902762445719888329819493971223019802167828025462619567335009165398965614619316085986569161005080703341928056400520284799571988397461152714160867013430825944375188115943558890310184851067375358263079008743673937947988837602521661930532220658692991905533462461294566181739925905371450838159405903812809815033237138598119129803453666148944052674963796558275898014662462091793196782736446595315791368124700149745036364915108645299314536911847536150169647742178863636138331408389280194216022106996963032034544706188513422117113507345607134160645866) else
  if u=2 then (72, 795007198467081475217880794941286429168673515916325445892990404022084558548442076494628370410314344595365267000712637475613679909753547435895662065811008990677529337939624253723260354932154145465104125322283344008179171429168124069352927835136572094978973331365811162402440709976958152371025691963857711392126711512830805664218043338787807720429342301757509625747632750487934890042606939485777394522017792208524607744756981442307939043690682055682086644646096006770037035507370905484938353983641698177335744126804856924415425162807776328631499869243070383987000959218308928928478497206) else
  if u=3 then (67, 18661450795591052599642151094421617166496503191941597006685931895803711172394444928871923782422859109816339221737966910213358339578520302807412773164577190931318887731479599393323792590374795809610691814666139358546277995903718629603428843386116214295082671045581117013233698871930338983980660212626302821917836697322764154684266835261029861622892588754246923603567247350712299591040387259466413060732113689585547499476322977485513480522743170330723060338788944668095362592684786865103927611029936409596359724276606818970595331635729604454319367) else
  if u=4 then (65, 965593507984995726324349768454962860188314063104605519487452684862823742732652932660814708005393920558201135204824255318878616106307641482439857492790969656519421531480551165385078671237762814754023561746989149037412368444621017875698418423599128871779004720610247131875251905757423092009585159321788614492118620661263409743538277504703906831173115619472430874918221699632060467321468459331315132407638017860826822805362965870562107171027616091323121267306380435487788051175687245102837095477952124357159104326366925055809475262) else
  if u=5 then (61, 3453917260197247118782566880707002182791191780410521798560461616846960599805662026516699222997081086999875021401704810202090538757371157249900046312755865208410846321719885632307082239486105431923238612203965173813543172604758933320816384130639329390139712632166373669608896025964057166178317023624291944439729398107319766731720048991829352619345901344184687397490389681944891143187971977894210777990971027975192536746345716243659368763746980855481589424079289093975306060319161777283906068116527) else
  if u=6 then (63, 85584478864944346138125676894025321144076035437920368611465413747588196764973892894481676179467786225624865499753352369209306400209144823387443249595048113874145840597160411908059853401297434279577848260526430619132927566965366675138878778769119722259577799513723482474385828000147520246251460193137449780979826367247764378879121158195718964075108792455952977061715864292668775269535384436426576471484040973867429036546058080226169707963586148887040264066085175321627546092762204569121583111068734243694092784322) else
  (0,0)

def p7 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (78, 15407668940444580247923888198636935433720635829290205668415779870778768954797182068710523895887022742275886329586123563093970479143605139803465767910628700205988266874728697181982617066339280742700869651921794124853812982114972065474704021497921126573805587927410450391468326086089818712424630387416541748642971581248032525834033733097586652596596305126220363414997260248919295754312710939945932740442454930916759277921213482793055075005545103966375075470407381186938448795777177715348106383457586875912714415807595644141399483823704568463541271804519599430451994888342725038566921701086033309442800393086477920) else
  if u=1 then (72, 168987855149454618615908225474761293029040966657569620528460884078741929024931889176444949223935188334790094668095688199069220006710565526865506379456321291933365708334488875576046550757658735143853931784264255226718280600350322173870884035006241002155167183835846104117690775043366164276011979153841131730534381315411217300246220571143113169338633962740063264057307987301806770505022291412040562206380773736827781623226745898227831702143510581252271851322367813683192250138578993560175607775662369378475603102236566656872394890136783200043719360672308639504456773) else
  if u=2 then (68, 8309878308310048816778482916167784704745248409467261673748392149137257144590245469249866444435139520130632259142622302185825146486835170711601732637710398807046638803997101024559072606531850606413176760246777984070581129356512534865582243042309925126667369409061087764291503128338021369866584986672499910836903096743875763882999719607956935061991566205796737347402562287509042628422042474790866961679236181087251738267027318429158275569886955214095868693926227926857663510781176015789013940464422765915267062444962281867703098703528) else
  if u=3 then (67, 124080692956188604161359135107696322092320580161551974322373740335642865424710631080981555952523898895746957431821889178161654553526880838143511897699935522614719557965512744639346202293301055573459825289498204532150250881494502544150299750538314777283602145906622022713290244253991851615352395892748845669960622610103232509967562411085686975036385251346635995033633390617611893119197028330601687950096390641103664785261128843552532119465432376742573133991215766942262030738705244707397711873269926900254201272136082901155431) else
  if u=4 then (61, 1343654967275991849154334197127694314467112449864257970235911290902797426721201310669506990988807196720750573732775136731139871390850549956505770302517596134785720296404433171782114620296783064145975549615864353657954155138315694729118362564586970635691113358391506728680955543253624829603270662146487990238479372861197775044545411243969514988398758808059997947971702893658142279466360812283946200178955349101939202959124624938393674540109549863737419608843228438223648149379893) else
  if u=5 then (60, 20394199427172189618101293092136314191108327260885152160487259742668482316123384394636929539512065653545690026484113591544769888140790227169919847687878493609479780700235242799219712093204852429592136406150499014258225255075036961878899382707143021701613204192378152838046918447328018056468994791667023244795064483154780208315701698622827514378921333163636680212627571124898002678696118557159345369840871677207782970690425822074961274163376879809297866471681038963913463) else
  if u=6 then (55, 12117496878596864298251381826074595875250397265175963799770849967172531873141510835712191808435061865608516992547305722930524617047300577502896476735874787675871201347988276823363467497300059533388275844437782077116608645699803779897946907877454577864949349136341394520063848712414566009458595119987403359935366362570758492647603875956285043331701693369972113318680845091789375727103437251561851241512795051020776291562933763636246) else
  if u=7 then (56, 441065442822617235911857574828522194662347648877263158732995302991085916210085995082778841502505783526693651269773177684804985659817041553793118807751462813795526644222669053411097463342379097459229019864396201153679143802751161105945455375944013699277064315362524896515323712986712590132487324394408702471224814174749909195876794331133708093798673574447811544817114823638692873034133183940510120067541401483085685792646094393723498257543) else
  (0,0)

def p8 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (80, 57403927989143226456632795189507148489138392900987668277602352998912504967844133328415974176425872225682901861356790875157231402607546252237779083506679982214458567856128673593924462081708855107737431392277460797921754620007306157909358857725726539703793306657387022409692181536736622220924778497407824870562932751554582679327039412898008533660478834569555846916552416977950174733247949267547383870437200917297794599448751471346138759790815908241522682392366434912803210170328654479148076029293523247041144406087488636869411355081843488563332598871678684031229688038180303324909554425575887851988210976) else
  if u=1 then (73, 1198645381153340578287324440149275203150279510922537073281401299580344930003953271905258013989073409488226802024299178677119046348836141953728402870513801144466035547530688745972457010149020917784481825391928924931036072268483647846199174528846453174532131310747589271387158294082805759464586034686507021397177844132285677225856417651880303834641512559891433720091723547169247493159443640032436542292418555560427334000881882658355162849439630579937654499824999542221449033680294443505289141264279038142751084887613296746106903614723613610077758103822) else
  if u=2 then (69, 945657538553259288255433916365754295126089493166486923843268880104762890244929749300352116576154840972502829302763368897607654748505245977528948317427883805683993594850151416468413320119452128428613472409026560313713537913182001537345971117369661658685988640947594463573288206478739633155159366886190739185930302613525112202868725301163144433958179316787276862801670504390259762544589141498766054060688585028768433977809741994559997222240401046363436625998764737256864774019909993930677461314241115312015499453829741558) else
  if u=3 then (65, 746598236298247806542811869190470913528932415763270784896735199218839358121248131085365836294310253599737027376993912629471019869950626331168884091490176053675282504456580188232147052746738318363744365117323403570864701753231132626094191608243679368035998913653856159407391485892977520806525913960054670609861794508495255819157654844527543425096124523461706647482788052962769927307342019414512909090928258181735197063682129961149515341633786198852454495478111234688460525318624997900531741) else
  if u=4 then (62, 19601860523192635558441358008575404459817500067003320720078643515297569685215479222569717882688063838241358829238875594558673875777039404703896064418377134824615623574347050737588994233465779924302030926599654159275338214007178549077812914304878854423505815782114790256933201080465998371449982129828621063790897805618197613308289535649843017350127981116249273087045709751925791046798757837587463420104851569509793380169546798541280601961095936259555415254442911129220) else
  if u=5 then (58, 16277781779878790277053690541142649896613428045052457489168471797345549252005809349523346545474120148978132121495067080669605402068164264509948097185023959242153527555187873838051694572426232457481669137946111487797531300452494182504132558214491883351715845763174746504803860956890287164526152682349059589290288666563312757177549520231183871957005488118594525632333051452234406439124699000564179604067527905724019232927400539880350055733) else
  if u=6 then (58, 14111364779418364179365126882552881347043703558964722738540384092243242183018947244679764260413256416335272573663885920467632452845257912895567147686676090267684500471671651073770725554938360435010936170825358424687633936149699024692660943286672550612093868840991866165166494698150625029778025771734420068331831658165790499060767258350369909959287553971195473659288257672091910759484909222584606703335261802438055324193902736229588317974) else
  if u=7 then (57, 517419456785545918861067989254420662321002935076770118755684517948428130230521718347204005540166443377490957932655727769179871174589865362022633981088828752811123223695051222042043752099344706283097091774182945266924398868701545373038087047538204353579214820206019065030373770335551293592347893097001006357146534626695724430147259637525239192413991824633278569187261854706395925441388622714321124595873264920439753716681523328236) else
  if u=8 then (55, 629790258389038834132447812252148134091783205897939117162307533537151072759171923701575947676003662273215155725034130642340649648552775725372336598796696543275778587316970844086483438916777047950870554799270871867164587466796335735188554724070805612277476092326850939713134829067172097310443061464822104887495287335561630406037800318731542512727731948680486165871920592794982808848935495552219240132688423224317864) else
  (0,0)

def p9 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (74, 2129542851447635106452384625898021589148224080642222552137319296496542452721584560007704384502629022588412594928930501804869120208565068244477530541506184417854084631677301194143381006745406435770735657013581962615834530293172233213568400590738165453607022899530362795253175206228666016314088453610975552451325359089356973217352027080718215172384919994737152733014415469728311983957230094479213807708266672918037006945301849784710108842620963196972452339835917061858192390700902018251501212580467453718493588000629185890690379368134240) else
  if u=1 then (70, 26874831276194988336132718431085131114326094610264164169095790385995345807839272071616346169622882534544531970627163052653524485398978627482977845945258246896430675593564850453111629256441235197894635458382081958014066113868860036780383664181657160925703117345991101280465014350528338744953139178564156737532255320477281693316424275267045149429534058474610160238669003378997167687336869881441617059510795205003482773051836570697542201237461806589591109864112742402040489732147464552044750378010815380249250) else
  if u=2 then (66, 339198212115889081030388569744337329666883005561509238248736226221255190796473634668318023634218769914478147641973086089499121367227846949300146640502714894663828135139302233700435208096729821372287556151975429432540503051613087428358756900847960274960800047389736438350888768852250208572547824878512128995194841279754618740404187812950979628181274988681530155056342641692553148948748254197033735640541947653375589612833999785022239144012448524416877103458911146395748916278660) else
  if u=3 then (63, 71832075862955693839929862012248615470231621933915904569926291633069297874309779175711376170742385178441823030505870859258832986172353661530928510013530080408234786592787622416598104258999072270908790606584632887797978580568534807352142030392278994432218067142687058193388016132741484687638133420235471766472832160482652052952336890235067462232926643690456435279031959347780957575064904524194615090420559490566062047421570862458078746326267511499434345135) else
  if u=4 then (58, 54050266929332815226194512245799768033313519745481095742586348671392290757199436311012527147695447349208440684557816846719588137097738108248142123611137809733658516293008661560039662276373453335067903987252553566351568552894750424980561702063913442514450762294105244163523584561339046377584762328254173514725323785492232944691025709303451804926144427640135696294875944477676486964662363301538376939908249967730553119620) else
  if u=5 then (58, 54043203571772411926965174589648708979663996642093424540528418398421441506147846805373512064663988972062096875686169459758309583471827594138411610947049173924057724850516366607694109381947948364409839152408765076016209285473229654337534306936915723522085260464639874057878962354004183328146245891542177723014417159993183689885782623213752376607636129288457987791701209867959571891897431633382475222499037603366285068555) else
  if u=6 then (54, 680690027058540931501934505290070921010088600249204582989529887410207137196839195235241381593031366682818983609356486992577041028521229778809726825689689672740959775459089096744712802240017507410189195303649029758366514122173196284563864568143329028101583886605199259474209394708786789394358698972681189326534497810832140976657192765164979261420677496642629321069324321775354834899335921190) else
  if u=7 then (56, 191958719924805600690725306040503729777721521791033883877120787468339728628863969482802507828512516039085751420879200692468070150394601774656234267409692330381485222340023515416825160011181910999639307983041329394117274037715189322795926726584684847537266369016854361248764961582328652532085033922755387386871300847890109383565472574152475414102863935296990026981848169706680500778350367929090906343500162) else
  if u=8 then (52, 2428820933506201343971380518395439731165537995721481346707402688029206529659331978903907680981803851291984525602232269095073204385578088653496082690974406541749306911101561307947566180614662609019280317355792637760305277631334810837218346270372378742123028498373968479560076915603545923294468040671419733444291184162327999831310998786009007559619964197434752588267967013314704) else
  (0,0)

def p10 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (73, 13437749110355734796090066554558520323170960317694622537667924336374442739679740844656052748940846526328220921904083125792892498481787902370582236720746633251313005143731045756427948420954640314809611760911099090572258690453543427028966623565046216988326935469769767279837277818030416281370166433475072191442853829352673575489099973080914072875551329832891456615312389216608704268262030922932765023580966822674869742571985982527445918107050975552132503293481076918799888912373819351636101633638296509871072) else
  if u=1 then (69, 2713737749681006647254748314881942996262182392365053695983610998952275091391301399744250372190956325406104636719402698733529452395315848790408758169694235511367431091412864848344207432398935905690986502190889402903542710905718526356372861531708166221287304345570468020298042543506364895544537455859768636509155110712750356452489561699280297599743898683964787481995738761753662188676945553145842146126811779323998163763719545798461059974425189396082852232171878107919027066722367) else
  if u=2 then (65, 548054168150059776326513318134857360900437382645862583883033541344922815352222743133866095298458009063796534938643403494001672419142162377002127845480984188936977248681082362317842259348512122129879511546567361230550988901741565211274312687308685315275891700386864607859080528120663244596509859794135203025076115021668321638187651782032688572398867580540962229494508231658416948148313046549142410761581127684213583949304182752888904916514322465531362) else
  if u=3 then (60, 13195114844013269571224643388666183691736643336866111049285476723613985931717852778659366378398017310906332283529110750591326062998393395023488412031820251141491173543025312432016664679974927009119542561273741757162985614743011470080224737043401114373290482866060181595916397872292211319163802960975043386402502894672807442868021757509499860417155571339384090937958770928334131275794381093958405155115942961031393384) else
  if u=4 then (56, 2664343899541946487668488432001657431652536369238848572686475793388530094443024638374144752189221021961177328800349406518643291063036036691526160358696377052811649918470018821788558860203969313129341064169535455313672787936779014260806692118887414441142013815983977427514224284651496640520891354107176685263677729084107311580148858028028387249595759875629277955720693703370318003489217944) else
  if u=5 then (54, 37832642893466334128905813675321812941248179754574423290676961005068610005500938679063420117969552864670290445374412841370903060807797974699564747101469215206192635656907170589949222474444745030528141831571462935062544092348679140105322312897244124596914731550675552697582573783392693124650523674514915931692535018193122131637683794316923564272409192298530136178523507597772) else
  if u=6 then (53, 4528696027776746193569783774082915379672913853499396309824714843781054105395005060459798110220242338142133321177628785358134454316344023358810404836218004974576179580255113969657411065139320920130743491548886834713658887653258599770880652573496102812415423188498630025619112793474637212748128998447593516332390393496229352270412879760057963451697071371788216242931772) else
  if u=7 then (51, 63341226703618235791120850507777174995010313781471971466629453412739523918947258904673424753749098072052183111568287723911319676712604793196059136047118541477537902020337043542978590046614075452172501141595518150653995189655321348088861745620414448925392451824387742639699767656134582770871948489811282922206234778523388040139001018806543490590170985997) else
  if u=8 then (52, 530551732848719284840026712779952305933316311400666810788417613231994419794289508181309492343668146743483212436337238615099007689237329016886761854421228883786119906175739285313086431756886878189471826491696316460956927721555782449548980084613294865836098893833553027553131842957488794974154126019679937947687445689601141506673246550562077101669066532987191960) else
  (0,0)

def p11 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (71, 80873854987926792254924822035990785030316131210818963933462073962464367808629676157896619143641020687317363600353880051177659167490494034235373074555734166626669111978890892338839373409293159993484068632369580511098759986025505633229916850242994756769050536151362733686369345547586659478636090099525492012353479758836943303157193448385867985534200644047032905348971704410252471116553479825713050406083338704168584149404786942699026253253414739453948341408064108378137376) else
  if u=1 then (69, 4597357783579680342474914670193274646257643172277610947062024616987324425446867730615611892581848836490385315969995774805329789967279277944224236291473691599332595119819463872441212030780301062780087144912650102831495518987728760015191289995912643635694431268588140260795144386351842528041903584878493069403558762920668684012827218934038174707939235946416797523409597104510575094669185080886237524223237963830474710672269162523288341317511376233093490160003) else
  if u=2 then (62, 201357445220519883231072097422990157533299038841439023633790941954880427490169224303256073908172671332526388123012059261017062858474382605713697390465280865470507372708884255485352897822074006513336795490307828781890785931966560426421176383364636330960100182119510385375430354019825037915759492903172507793093059176084244006730239004070252931019376042015354556443662890840068268768805143527102768850560656798560) else
  if u=3 then (60, 11443680736474625367720423692465077412088062457874002888315151114516071277270304640972922523167523380428640461313729060464237134367289389506484979612342825300303388779545645238075122583279274481287609447796853227709346648479684875125517571908034597701563954988212862109191463707447295388877295425543695500759123966474992062190173758073386401762366878650457076493811844776299256868442928084106744191) else
  if u=4 then (55, 8816314605425673146859909710339271684713410357960249245380155621979468364075468379823783122451990024007535998742878318113778108421619364893574367925728061126536055690404996153103513294904715849946909272165925887558366071131175857646514094790839137063703864712223444271481741069040807078797717861364086303468743364707617098963297444859221508808268479566346348993796) else
  if u=5 then (56, 36976008163728365152196578412914086420142276980649335281983405113021046933096367834100747362118213015873740110306041623281469338540965484849756119939381322049907067016359997121850043108717237762669685256157770208397277766356918333132309067749913925510892888331362667611675834074146336764982206096633363200269664134689798243833497199271947325748005545950224205083466829701) else
  if u=6 then (53, 501216428568204740872065173794923400583286217358604413596473434993004730161808471161698370890072892550309184421165243444396904815931005397278231462207999479720815755618995942630363278017101861360481019327100942313787063364586898319812921538769745435973175916021830376683787708494796042290623955477463361823941888007561419674931842117549058510379099378) else
  if u=7 then (54, 2101877566450986184459716084557879254201150693388045003536326268818868564082540758438436523306426978402551177190806813175996702344702489545851710733238545572901931828140342176586607430243196026854730767563870942313731716215422690001740603082296068489463351898172252263295976011825288724019086260788432147850687103725083552992768548330551999584338296776145820) else
  if u=8 then (52, 119539240917000970680446515070158777500687346759749679569395198637515660804567419504771858686200500155163765320721167235264093767962571978632351748158198507015909204628198786413783558215834813546919030204788219248090580252318138286986489994289371373439285333371893458962644455715975592092706589518616651160955044354098520778672274548253616523320) else
  (0,0)

def p12 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (69, 7788239139227987346357557568939727073747974370669298868500507041870209831655341743402482090926789672557387362292964916277590044393676003780182268868764862723505894052685705582052169000732272267173485494811869766219196257912454223142446423892097106090135314903106715649391035181684118122125669751845908124682515113781761424354364609324199183668517217757585818241190651060040182531039726145796359724740006024033050618557737794716352203456) else
  if u=1 then (66, 844401562293316928000621516163695572547279618039472206711974292157837679197830268468091826864474264558300782563142083693248615426711882718863267374485861184548171429436490606391503402484724138783186811940011225703038845216846771863814039930245219336117333183755795711492358969550559965836007710859469671101551963095709496084864754137020382937026406964921475297548728087831261157769317277161657943131856033691293239382) else
  if u=2 then (64, 191985175456323871424905887923302882348122409415850391484343864840380324770208912226863714094745078019269128931208234985766167031583536513668507569021937662983333502536289927218934598994808893168901889740225813355552075980540463678238971212644910061111221784623520334214686598245009071238052655402657848600710741526327124684795713557669650100016712153836827166555130604453783236135251781253972082458360968) else
  if u=3 then (56, 513633527620299280227848161048652787738835044157873659902462849491568691140419020232784260748099950424080326769998496586655179817078399289525643622002173575496381159317326796933022181826353094250052269920417690089597399729610952386179674246503195030060063086325464999758388750493588831691840494014337807324116489792487674143421778478975826683529402384823) else
  if u=4 then (55, 244718597228123197422251854443980890590089505206200078249752183126586263401483264463426597689256145436339587087026898338922322386770480270380765752396929241134083129513393606975386162107472664524550880541099632791722830471223849115380657983226273005559611645529755476516550443023076647184234954065815158662857219551787824327021401349316396385613764) else
  if u=5 then (51, 12650120323339376528118817762013011432957815789384134171091187702548359936409586536239195350248827017496951234979879456963333336909836340447717292859429032861299231211862123989476389710509103986114984592983856505722866516919193276884521222828752600748487529738568689689692620311322038736779884592460689529374308967791137224) else
  if u=6 then (51, 12648170834814123621518861183971604984166023064995693985492949895813224516704448978120778385087856703248532394006253491351045796607257564229034232483919376544286077105690646298675272097279934311537675078565101699482615774009801706073935746907090783892876249514878197049991145665906655918802389042457303422231611763706351624) else
  if u=7 then (50, 6032295039044702428831723089329185436265843892592860668778654541162547757038214923328097642810092002321177375574019282018565941515190745481047183200141372655333919389537616718727970037830614520336165169972089784553238135699598161277734536607209301820693414247588627000318755529312115368717770009690418596581313651187) else
  if u=8 then (53, 55624141184957081065479505533165393586179530901163035375532147317028476619125455471797067653294791894635167837952102302369451274262154401055108966146292248597172030285146730650495207820171454579939387723499486409670528861067968013118252353369251205149239058662389679979733654914690559070053002997868254982873648452046501594119057608392) else
  (0,0)

def p13 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (70, 13834621303795792382164637111396461387617771913546673918771178468522128209691573438564653910801592526915910693462716246951088203978019985366465112104000490772367236518222316526204565879365333578895111223700215386833450760564349347390594314135841335984365675650845483607957049934767281641687973084262923589270469569118847707517315657258936098192962983833604782115522716213987013030331508085759992851776363738976427409076000) else
  if u=1 then (65, 10912687725708736603552595875529470791431404839036461128116623760036051744240550140659694093282354530466270895079842707473010200882207343703981570993258398373843192903347837337075151978905558441098703347088244802351660572563847784837626092611395720279540492685986472578295991098110975695203209458769139482231942214247843583339351581385639481320827630521349245793447072770888550414463848426875) else
  if u=2 then (59, 8214177426299977959230279077354993072968964847385547872535808227793113601062826631906191944239038888557589221963095775610900152563297197901640980500507191805544077129932252052715480171769372677385201924912300225665855747177069644121424186762591274915305529377602942849491758661249470633803331485311292055690459645288581437054999205331166017144703037469500) else
  if u=3 then (60, 8609227804084941701008773247129829075990038069170115713875297969185179395148883148031392414831699202436960821116227189742556371414954501376726719280625716556133475395766102671336491533735264837433767348317590574263251955737210547243664737625038664892351986646029761474655257142403091589343866648229563140470726986700764555962419693847125424868365111448744376985) else
  if u=4 then (53, 6176539347345978629592313139040913902406612037908309371490303638994833813745411198201196953180879507966837635031452236941483736548607974639710872760213035993329042864135616904097145132523048361386760796119002881297360211052882905812220183963165952715878162422727591910580609444943649877147583828034747533765873567826880) else
  if u=5 then (55, 6791500231244238448139123307270540855387415569971670165282959778677562324306684329832386863504830422759818377736338724194888160775385522528653679000193385248377712806363619963607434189936715431470957866916360894078756090565463478812372505710727541943882459120419655002180203660356671428890948228821082278180682130691270560532959900) else
  if u=6 then (51, 5618183971946266172203736896256346464940953216739780798782503841884143197635095981585719344776099146946998239898937407024225203679605566438146153465055029743805549702749901083258552605469025016264102312608526121785640498668615938329355301908962970942995735627034976813896630008482843893024458428289943418300) else
  if u=7 then (53, 6176867951093114350869325119970224043951496046615862318010541013068027007520366910006816473289398249229984009951845934304511569784077404107248260244239816713323159821309752174380191535720423005512400592755984418328506599685602635739830364089138042346758371146608860380150178731047098603293555258645601392203741521681925) else
  if u=8 then (52, 5890760231770977347480214144221285736163151029355883702263647681898564807222198604747176179297437372718881637142892645073714892416040179362468499478132566214789645983407347601453889510191585694049186300132660862591211686140485957419339659633714776935016264405519099016276591145737509546104325851726096984270192392) else
  (0,0)

def p14 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (68, 42629833488558184489910828818093937988344708636109259932885787527547311994431655908244838153850683365275778197142568264052668433781906773575022979224353842595329989399833714118011475950507612360643573017795909215978208821339461242859562085331780644019440367518533036471204242509060559743349999852434289889311710529160632055163964137421783408420877035911798375635908907689079823743330379072) else
  if u=1 then (62, 2052567767314277415794890642190983542424227046672621338717568382531073287821472999858638364079007382832719749174000717392293542319384978005866357664569189224772725503912861873025761889691536993666265163192084144185281235640554184524952166850434596753743280223599860414560090796960604204901702881909413718017124055611433820094545024136215219283976042956637) else
  if u=2 then (62, 2052617066999319143243524402027450909386506671490308584845882077479698226239902922252386941412145041739930081499716639440695487381711825250980770849775850312827159572003819964514772183979799827618348197832597986317756186598865462649568301963474425956194513031793549005281343320503658145323080624592405307598803591981895670243434095194353487590870851634062) else
  if u=3 then (57, 51796757103568591545359737224583050139765486438152148087888346898371662341303527203859737311738756655002209292990462669046085481378878180451869721927299961326851259720963773425487261242119663480449292079493534210259175266092490095896990622818006685008570449331165436378286311878046328851938171890225955632756156745411443413717) else
  if u=4 then (53, 685758467447273905691907863627061867182326811088003530716424785475871239638046775858934593941473795641675874701428805493167909242952617595637153095065597647533506516846593110253519535779607423760016932626450662226413360440157410293328230008812393244473304124102868014945646066636505348669527399620811832) else
  if u=5 then (51, 2494730329320620349761455186040081683113832308954128117760750133934950999675834321352174737211851025357844752168082657852341017265042986178506310562195553870126149907995341162586576674295688461478827900486443704461598596026361416417856312400558230043792202946404485067742324196615160394883687) else
  if u=6 then (53, 685761305672678856357281301979950601209407323001408394035666211643930435483628024860792959858419883256749952020004357746907936287530379083744980818265311704123796274658712653534032783064762386996738197643427945184940595901875980607650490201476077853804243738531212697046534423357531917676347299567310662) else
  if u=7 then (50, 4758540635776333167448383784628666766263123007693845588673539803156262217465028904734347354099326194951745492170205400931964563533490314839512478372153671890994832962549811903632533618523309150964187618389779533460632407959831826733624947285243705330340314996451364388521405373763067512) else
  if u=8 then (52, 1308087269560637858656527499919537038086466389188460187270469757695789768856372651220837159004768817404320924872858544056018500215279950202136638331981483783614961411980956567973150685473557375246746576831260139952078921010823975698546697157728704986273876264356750046105658217515357962258989648672) else
  (0,0)

def p15 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (70, 9925850244241194218905742901225020542241310562970008217342892383438440759793858101848937630775421240860504781071352449314498866540369856599877361202326192835741985452540674023327051186131437477198152306578702020662632028461917605730859686561066214283628790483919261392083747952319694997247478169658558674098887619399886986395165581697494333855887757657632226190694859066515148000) else
  if u=1 then (68, 144439486745739833159500362258069020204793313102907920480764823065215215677596817274799198068999187798798524039143857961982099640583716358952346422746738454356221700003296650898422861311022628336403715586750711025664806514943469910229585643433518343183218301919694657370517508878128853931087767203894175042083516593023913887291257497541284231498896952442951058226433899) else
  if u=2 then (60, 6476830275600275125193074569801943517525030191747948187604557932190102475127048246344216002393147182379294027465754821085834577664817770132364242619243550140864747387581396651999466411823672151217606812512174049503322781239097087994340218486791697138288828275387420460446516045833797136294850394346036216643954548511392628834) else
  if u=3 then (57, 359523792300010133793525327082224702742536182562147698761445380082126572277395282248130046013783409945334464911628934146046114026042709664688103521024593277544942548738988036860874021992361826557941547493849500544908974820269261024892874951047680257852395703062453376135168608724463466069470021991695673610288) else
  if u=4 then (57, 359538243241244916251528626418527886594822801235981223021316792866166197893318648429831395453507386759672853579999763161306858334097639569619983587566077531206113137783435019915544624046026396080113461754698281471559846204427522673940711891476740812147382494115351276760145607803432024866128507467175555996348) else
  if u=5 then (56, 1371526543684597391956959745166001179001465944213842381976182421784793451488290950974479101691639956006996345606007409898644599314657210904482129069359671952184505452622791124436615481929172759612988303016267743369406911110779750066454834407209752780155594439916461907718451944449351025989911851347051489) else
  if u=6 then (53, 76135497145776335573093300074395137925443589027368478904811137301444765349244329162248748488583636457930869199276641591862417368965782283584901090125414648807100796055904896530223128411362967274523878494027618247246993754272282313493634019567032578001820567080047731642977838001220265348) else
  if u=7 then (53, 76134968391344101410304172153398125767854631378304324404163895777836076206535234634916030628725836487157225671657046911092724946901572791852859130023671788877499584501407593208649609616091362480815852096633893920095386095308908524045705376861637475530887291187900321103279677423633597523) else
  if u=8 then (52, 290445746645735819018624987197536350822786605705397921743317940316426658260453835707317947402314320753409086377559948834657104975498018925470411828981380584228672713761508292247921458091479026330091832144607892436405050512089113537946430228492051424187300549320934213868987502283232) else
  (0,0)

def p16 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (75, 325247099651685079812411301235657931001590827235573237489690056911152851389147253593670916407366481134058204615664524349880165540615689774935569609827546799585088328997089063389277627747971965765761271695867448234496877678756020966194051769259776597720674338409770165587674833122176715483718852357027579325039256549004662081721534073197118611980217874093850686745620565497644542242784) else
  if u=1 then (71, 1101984526602589169367941321323791616169963902742075730176472339240478092094016655868425113517323694012094248381530061832068655500573124415546487420877173003240296376265256469645577453306258968815894871705174879259287369633537303586699938074494087110462046101734031925201148979751559556371924191778206785901448035261428350348200275951632381405569300301732449018174) else
  if u=2 then (67, 3733633269224268606360839593691250707848932437834556636471922075859102884955519393247312416259038717766225499317058514549562230312943971263503184750999713558570536008776934089771496303741996397317454438853035245306166985136737235354771181473667381360779223978546467677696274713466444005410293699072069920866439733345679005916712197245551477044) else
  if u=3 then (63, 12651172671509178612653367759886636027631049945705438818155025858705951897282431264107534748445517361260987519853459939596886925641900706447851465463796469387166946668625909456520998346143240971337617006191159353019799929958008539569235288648926800224542107148202075448813207234735761155622117527665501560290918716411772019) else
  if u=4 then (58, 326750991321130351370250901078021930137560957730575050586792918608749232755228590713407753173703345534170262084544548164662226976177668319057009017217373132361799941780209014785986859576282995092559312450717501545325543055982058736761949864671282964549537074014193539119098765413307890256480046592) else
  if u=5 then (56, 19051172428083258312947067167890508003534657892868438979749071604007728963934940113852955024572106323761490078963439124759065939782930686392299987974800471102676385323603969153109885768995407744003000852995581690618749171304473386391703873063062805248832015769036459830378652467838378531) else
  if u=6 then (57, 2493773972629192102200909946177057067066609578169038774318314295134765474202455181709828332437333051871498968188706120463474604070244638475246925404587159515007988400327306514462826643397125239831712677631733575150351166947037561544688895623672981929625686779995321874855656534719657621056526) else
  if u=7 then (57, 2496173992519204994479309978719141590711413009109040723039264112419374124939674165928950175570368031688107552084992118451096931778379136328824200037494169218370068842525555872425880370722147600164785099679019697123118566513584980706530040618444321009438306113889605242256126655685157557068116) else
  if u=8 then (57, 2492893438893456033123335325156793937488239363816860138560977408104392256414588554487880869320867218645586096259811645218825753532354828060731947562160616867766934637915213950268299801592907324479795422166453921782753576095290239888585634541876162220727243316848462774057366137370735507637792) else
  if u=9 then (56, 19066519051714399273701497471176502974457364572714342908446078204479286475494774054647676481376551573910406432661163401774247230257613850991062540996478494810900364409576850285603282982223799366954345235285500623648366450115931034424321464654236921359527521958212666983799781691937666656) else
  if u=10 then (55, 144692543092637171219584144531183875962835078872866304422477342072583144962534693976020746917197648540290720604952430537848211327594048688022229534688187684401413806261658458465495808147787067120689293199329762002714626938241840557073533309833924949418150603042634056437569390521584) else
  if u=11 then (55, 145685081773849007376399935498538146578725753475805174208921020048983909119635660659574898832162997754145219785425560934754550130162363651079629738032947430238102487272389991560393522539420478050016796881691522418254577646170900068663734238751071573190264463214973509166605218748304) else
  if u=12 then (55, 145051841010961388464887757981178374771553498054682240748730478331668060112033388055924739858918888446612391229174349591400219176432286850233604432608225356056118945090359639150346726157661762064633553373227924680137867911373821703623735388077382811672894565062513987668313748039664) else
  if u=13 then (55, 145387623748992557632323751143403301472173445657498198820940151726947116851942277906488777783294569535835736838380529844400057996195251503470216815573999183088509657796455968156521614453769900670244946355210706081884318993502893137920025826860460202381474701947988462550629334317424) else
  if u=14 then (55, 144329420157887944151560743034059217591845876745679743272806779638028863508441228015223382624836338559355078362669780790996724598659870668834817140269361352075009317639333991693986439994681645001938595245727221108197120431668269470727196686291703325569218570301596991265300753709824) else
  if u=15 then (56, 19534070243801266593888544178290818460802936734939753305055355468703349487118462478363876004360823885388495524197039229894751363205095441350142767976172513116454968275019506361759384622833758948706255198986304590229516744781655989674211505578511589926069680664340374821330409364162782416) else
  if u=16 then (57, 2494800386918399781654131990277534358178570274704783567344333637346730740868426301553375087310732973752481663199284255997771508895777074468320619839591629427672515842570525183726475045832088404428906522317220520818888542112310872953340947915014343044125057188435586025319462932830089084597216) else
  (0,0)

def p17 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (69, 108662292216019855276302697844933262504485558014272099156025862433177144512255768769824276962231053637039439560620099635473898217233304949072219787690854419508919563900475379769575939633991800034967133185089428472170731630435647999038815404375528607525369929561063647949029407056325356963641845888639397692789323804220770865958745440) else
  if u=1 then (65, 5890546367982041064516314493556053529505343159213595325688502678774311886726149828983166750581608727198151667879517820784288892088791656214584302395278345948251547955516560726399593618849877092919421933606173010617267482398503235189465483913484520355801839970191417359662977070373538540972397616028724390239622600) else
  if u=2 then (59, 74351805798954903135284634285216600780199292874005506612378258046842459000685625114350254322010483193885488531217105577933230140926600293541567624901173634000280509309708923391723011517947690848710107035621450123547829145441161929793006772371691493073302297748598880869801220250907530) else
  if u=3 then (58, 1134527271927947930931879740689171684608349563645557198910322003268030976534913285331587730460242460723837773680402218356254439695752860559857565510636075741360374165022382862338770373382465547760310883253330545125386487483268185421967452784984627175995607608614912408923425319105) else
  if u=4 then (57, 17311173672239575365825321799582793904040527232396655153750389383588247880970444269890643014572031678849482846914952307426351812599958549185636943807012423556950666785391744656863019006220672136624502086114068862536323805297859074142429252522426290415652443009668261342513120) else
  if u=5 then (55, 4030593699686874270847992095180231009817554990865530344215536580021693535255859219970609516357920953565659551900236298214137509207126031302507923902622379833857678876626552432506941132370822265834947891070929920949469143436590075051062067735974090082665325570994025) else
  if u=6 then (53, 938436750984474005100179173656069777315231320734371532608946302610671691643568803214675113773553653662100569364109725872356980518202461611978676726204960611425646452753568216790863188717497127746329459509543106106473774403639014906057629447294034502608930) else
  if u=7 then (51, 218500910034027573589940189173131882553175216179673772655359820760803094506857259981400170651669826987455280603240623099535023431058121824577424794957680809725064122899846287881489727089817836735100273650814091775508948018653537553490610758463220) else
  if u=8 then (54, 61500902527034297956842407726946440849013492131230200355670130088624835211754326404178144886939407156734571968845258115964875971905940637825294367338862995339955105056248356960202143116451180984405372333583864562224922664413661716811981993332279964199012228424) else
  (0,0)

def p18 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (67, 171449876899742654546323600221632555899542265713697450695456058315272522465753347803972403190871089408643472745521953487025857956332224612432883411022831289461010277009061161994302568194188519658144059616642826535828807262920858737723129090359404508974321100851961140575915798592276203499270481411244192) else
  if u=1 then (64, 4872677739169020905367077420127004105095284802588325786709113004785787293409958108024956279646725310688336051756625542311915561378391937478461122871289809133479859844500186936454416450072305362394345127652478716001039702780540505295315185178414253353808729364770269468800591747252689377545) else
  if u=2 then (62, 4537983711297898939758009517075636465944954089056907119651632360121607974746132638519252402205134488288193789920793318080981692476001754129855797726927625644857367353750546478305591214300700575852455985772503143840041744230029171833242502366484386497874069386215741634206703525582) else
  if u=3 then (57, 120162507250363530743860971606595375333551683487079775034577297253118221842064749186066994283930227419392663479999430849206996000216178112784640612592042538502252506366174803541984976546416323842082588081233056827084679722180915210051492081066444205860856602) else
  if u=4 then (55, 111871005591919045510266124045793073873056383910315329683124258746024502759061063007316873161113249664669196025349307198413228667162706887087781085816462394907589474211472352666661117943828113399001014918429181552919397816245048966610028085394706452) else
  if u=5 then (56, 3665782918451920990682936558105317443030143051522880343778498684635482125867330319867467728780945120489967580402839805803413054906273668028621131786945890034329111555721909373346746052542106486501372530776852673258006859269999379907003997275242002321770) else
  if u=6 then (54, 3414033851584894483091146912042870867637845615652298404438207600328192513341283448116046072557439517789688239565029340831522129852988763606020012999597158409272839394553585307084949487496780260066776205493367751435212002800525254574830248823902) else
  if u=7 then (54, 3414019509555741445051227347777251132633116188510044569006674272398429977110212148385200322952631370262038238887123352561030695415011719300552430039900665089438039035618502625415053820119674263132830793154706241121686728261259529083517047797727) else
  if u=8 then (54, 3413962466583505057624498027538006345326185141984573688981619859659717391561419301455759022388856833484238846013281219744371570295270984585991474197005626573652720664061451407372650164729762785609672475321576936115630902905070334559166083091568) else
  (0,0)

def p19 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (68, 19033230590622434593431053768301886984591961688969661220352882100355602190916966267491519497875487755767532108896880549754453292740693224910340066883884752796487680759254150612080436306853875465837032469670642306279516107730819301327588318437737581443780116200240740246795989383636176032) else
  if u=1 then (66, 70909156102885803133891604214194720385946904681929191742220303431596364583683356798690508170065805655611987246714044891065355261759438236546970346240909955534828822811127800365991979142381003172366023079218259120984880105451168295445579198295093487392788250852399148660235781135) else
  if u=2 then (60, 3664938843750246585360513541196623824309501999181779544153072587601899745479425339734921654065357471753481768278965335553535948424504844178252699681270526161925070526242439218738552581162426694644088097201287106870344975361697382190574782979842079440532) else
  if u=3 then (63, 16122272418183617311417859535322214254782778024928163538342387897299466251091633803872335885547909993906584686611988650899845600434314054410384017759982756598377119876868892553349820258249339444695330817250296105215512057722437333790988799634030897221784052407874976) else
  if u=4 then (57, 833504226543757117996374695666195781657048504975487997312887839112826932252663270396373546026115098202741467698295290290259901451813124059167726189723617927606725486858986863101817994950944407177217118341308923081798827357338873435468083288) else
  if u=5 then (53, 11567109493473839050426481403601301797212705668959766457342010955817118909156319854048831779289109365024618861463526888874568106377765569830973111571421495048665355008545601118657700408740205630548494508016946781667637704593) else
  if u=6 then (54, 189514711769685780153773769149668939028961164112742641079376838626740668930669455335355121269562583631218698241001219818163735100620489361916095597531193847341726664359448974381213876615709036238161924921771992622274959435124190) else
  if u=7 then (55, 3105030985126987489555430763989437280860255316760525551627209907009843648666835968796988389445256388101372547241084002699325681301317106074051614987361206227190817003622292537024744678039172316252555084190791731097754302238052103671) else
  if u=8 then (57, 833501453169457381472489271693311194705754783723532598410362345679949506313923171720388659899729475430318087084146602172659712644397933473138116912686870988192023293265932938401047232202381445911611438478887334335077275942204070469410732688) else
  (0,0)

def p20 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (68, 64487428252243107310567388849094799284577329852135988501997038917744212548533457207319305693323259137947900663487195300623734845178287881239621199284173229893614338563693083835064920509753303082523277530209096689418439045037080697511857490423461626010058682548039584) else
  if u=1 then (68, 64488891646928729839422129489968040703660610981281532929892265725040204672327934458865388652395978151285387340943742148292049862260872211480420391781866551600580875367646268007841462913346597879871164912749468000297568384293634090890463013934262448658416982307973009) else
  if u=2 then (64, 14319995379549775520828912544351977982065545492062810691728919819895330007853193654478142766222214031497764090642784220617050416577965400019550465704457512857958846836841109537163904512002169230548368069012234796523436942802676589995825821989713461614) else
  if u=3 then (57, 5780859542103742381325509090989115060091169521154722374305086502716730074194494344672657341113365079003583258105817827869433757278803746732115123837478386704665017482349787462254770372440285359666150186846563517180997713601) else
  if u=4 then (59, 388126619584780057133688906361611256704424041856711890688881674410988042788632324141861466989892673036593140564053831998537905243947681363136005040936850478146386320097183842668348085953672645946025973046577414610991189303680837624) else
  if u=5 then (57, 5783580733939463955947097312841946544372744691876535320867022539491274881979833317449336640240633065566308519664229896385103249272803326650454847564028798935865673275075677136642189323369702610577083676732808210293780294266) else
  if u=6 then (55, 86182905427734000403904399174651683661972979153628737767696293808013720125730390303829984145239279915351173297993007076392099494905780678090068175673614573090901924160731299079842887058437921444389518964853918961134) else
  if u=7 then (57, 5783578805895644778532298393485089211742592433676134296067518964094162928393494786340776309178510791536987898003911508001264248620315165914254364019095333087238308818297524041270215554088424271093254271267385670801807903416) else
  if u=8 then (58, 47379405307017993684492719779890997961386881391439451454765709482970333937904268039523729322350535464138386190024374585214539579485245138405474059318853621836707168973014579389523401010197937724613858759437564893565779423743256) else
  (0,0)

def p21 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (69, 895090102359535092043227949627911578101318142989054243075823406740700016345920333889033115249413740108121141250279820547437447932089000581224202997206228439603939796230800148085811024666012447789443779911877669049344170001676191469956002393261254880) else
  if u=1 then (68, 218492585329584249556022615276011687908153853328971598115340392728620102229454973214103248841387288580419420886653206365651436839064048868474857016626297671589087560739722596972064163693543253399569295769697479259864714819325910748540519165414376) else
  if u=2 then (60, 2755702384585396718532228208579083877297736547446640801297925603547056974028938329269208760301897820404440274526939239469158571197531358091304049180912043084588861674923936318825834633094880313193210965642646722742706) else
  if u=3 then (64, 776258883913076495223486407659217590353547395639706806770541079380245845785198114991303947875467826975499137164077671490933199035691355904602846961309279006466621059194364387347063496161107896885083394463407617573047863443466678726) else
  if u=4 then (57, 40131136402290614409368338581467814129616470095042939593777683764739824371547484025906308756682999275741200617586010942072645440674297368444867519059225566023445890257824920943108401829224546536755490801520) else
  if u=5 then (56, 9797871262601351415294685854888214592971660053804199442720040325189325746175148522936581672463560348386600344690764246757952669384819897266919523676822792520330886515338483256820604785081409898132340121) else
  if u=6 then (58, 164378296463780517842080611526385422299426736520904343501100043058995284180958322241071001711959261096955245973945574497229819312245736823555228220320202828507064045337560806035906900048334059404641660251720040) else
  if u=7 then (59, 673297271284704733734583700715977179450523496617238889541943116516428068908995279378225635914138835967166018995326985891013347715847552091954139074253902870436714727249595764883146078348256639751383364396255280435) else
  if u=8 then (60, 2757820537774112694841284346646838652698848968929576384834234104929656063016140822392262253564243656697614764732671014102516288304632047962245405477883689888474579449334192675113211304448816198930111255585336592014104) else
  (0,0)

def p22 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (69, 1516477023414198611861751981958047386788768440353044527901164135865819999941694194645012745639842609403243609747530245152300737292630048915283366526843325797421609859034291302806025485821039399408594933084579282474304782013761952) else
  if u=1 then (65, 86198726372058701861401428060199014380657002352957920279746941044976641759614786834006270784290966694849449583220804455554623913498011631611730285180665157618145825103805906404156923147330276203934340932392809718637) else
  if u=2 then (67, 361471713563494948404385160861104895399095378531369404736361163229176511349071084827644642797706020723604469626661131739860494848426812901046284361520543500443651622462660850352971342683399246791593788110134571039134018422) else
  if u=3 then (60, 2391762118805073400048702338286963561162255956045432000109838361119442965081132820244834374972036415309452628337501775145808391900688853638323327840756783625110594807279282033089115443808325021747963) else
  if u=4 then (59, 1167989551175453634095074332866323793837800037510795214675275719841239858156289664900300825596124846633746698961267579778996518307803495410818954215762676227526342072385871009234499814748108730772) else
  if u=5 then (58, 570334442317671253537895469835766022982408276845446491252808594920629252959466113954110777601063181571364721817358002309484253542378250520142131118416493357001263931677568795430244445152502922) else
  if u=6 then (61, 4898819823224342180305907249493064100338139288033025236343028865673968750593120820729668245189068389559521937581976795209845775503443189999657656562232820578431761052675272062852499752413122616785504822) else
  if u=7 then (60, 2392091324756696496834361043222888244771518220143481597167194822628116407031198505534869030377930034462473354709027025232885626626031662473551725120071474248037113773919276820184700608188066271635343) else
  if u=8 then (61, 4899017134073518381676137605415305621053109633722484405317328444346972301804679629688100186212407356175507416252434090844102268332074002682452057600270503813741352691396023248237917080095557995806569648) else
  (0,0)

def p23 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (70, 2625796593277751329541662422644606239900580557188423917916011857037881923942087573102115216064675864933578653741562687449705209964227903901110530312677956503270929401417045504373821556857539712362495938276776000) else
  if u=1 then (65, 2338891019778113100604652622707043570894844914369674542270538057363632974306670016219265486404861326733781639701760470527249751993612797721851733260943032819683452415445053707386434068214361050303) else
  if u=2 then (61, 2129182602385547056412762688377735204087711710548662418888881932049184359487783068690931732245744895935048890153861989598676897946812065591430646818178510006645236471776683427783486098) else
  if u=3 then (63, 2227780014959444043759694952123118323372743065887928316710088008975576454491617232798035867196675978909618410211202409612147458114075362878875128658185270736755739581938415851827046305554576) else
  if u=4 then (61, 2124506793535842656786118026994207554715808433425353292476371140218430843396470867713571358663101945093230378282703579863536959531200849863188804272366240591034093711055560794705355528) else
  if u=5 then (63, 2227751463979534952511142806016176671530916857494292183367791789996934270669866994854913751612940738351098219451335521888569424554152703557555773992834321600463071227018734303868645261934206) else
  if u=6 then (62, 2175558713711345866002798237431820297800592446803860397740073491586028185489007067243183121637430326401615925565562936197829643868451422123660125415781502631858236494485624282518759813750) else
  if u=7 then (63, 2227757266537437061450523511177282072604663239417712155007993119926109565982690330759145425734295057159030320500079618146748366892678965531865054901488579904274653123097661127479163248970706) else
  if u=8 then (62, 2175536365577094621999647452879060973135842761353686001001952120270696433765579121711078027477435354747901615875840468583298510714113914378169791281149504449757018371106574967281250648520) else
  (0,0)

def p24 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (77, 20548014227097736987704479639161721466865553135396040373661998257461256826727846762329403267410591566909206413306927405521017566129422810147500892359175384081191368837758061374070983621244943021773081156538656) else
  if u=1 then (73, 299057602964232412932562764746345576729972313990222054057300313248566871136613592219420060400970624263537670800860492602824086107398871312177004543999487283262001897723529133633260908370366030134651) else
  if u=2 then (71, 1140460675416016624068966973614195226322537152364780157284273488325545319555299011596667850426837745341165351379193326326570356243158356613308521790221487668031400354958390830324397550435381654) else
  if u=3 then (68, 8503471263507984817968266619236074495236662314735757206107865542626472981361438940875355072178462369117784873090387641125157360065404913269573833188416122954507702268273483279797712977) else
  if u=4 then (65, 63273866631159097283234681018986426869503609177887035423256267432452148056392451609480979761116576245834585472422044184416493015632634170516899789173795439214248614872921954856) else
  if u=5 then (65, 63368014681254959631349377691842180951659205341196020888236368698619290463394819167922055552428992478898201415648259794596595502756921195780087717837314775931252675089742409541) else
  if u=6 then (65, 63272648769529385604153002088797137514830178981180945884446731093679725637296061929783707568312234958334514955149565878854227222842591727120815069935764083296476556194528631516) else
  if u=7 then (64, 123896581618923325271604348167137502653220806053611976041516894734940581663348113928068610962039046562541147649030779544441953320901181371108896802753621733238110466105609042) else
  if u=8 then (66, 32409740469812465358210942774167427186171796526094692818432180772656354601366623354269911438790577155422334588398289641336445754001712204973319752115647580892778583014170878950840) else
  (0,0)

def p25 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (76, 531007121075506501084769189405670380420417477625273273212957932051025165876712926865356741950650529487471173937236778208227793128584557916682524290332747977185340666235990798294298784) else
  if u=1 then (70, 1885919494088866099392622778865699962583136951389227885744870344715231226643869187079905094806028171535775296329973599823705852137680365243618536026325648569749694047625) else
  if u=2 then (66, 438927077064090147017125789312671458660311495491953601747962236997139516321908286474103380236022050074801279527304133463299084627601311082156662701675275342070) else
  if u=3 then (65, 1719166408687278315508613768555984285015374417404191972605786381670283828284103436330883718301117437906958813217956350644184376109686728083107592274251808855) else
  if u=4 then (64, 6698265162827117798569345161394740053395414256279563023787371579739724742918329475505422743575360483842561019244300270938305763650660703114707125385480304) else
  if u=5 then (66, 439532259912112059132768420681239316214986116959181616890352584168910721060869714001378460836058109336986047013749609711334450517067451789592356322413612697445) else
  if u=6 then (67, 112408571398043579295761473280189281421997860356363297862266047227264091472153306469308051659772189229396320660676279961253789756515620862451889664759548529624870) else
  if u=7 then (66, 439586269117817592098320406423005871875588950120707670672241448319700446829969086983131894218018556291124886047156482105450306571919440839211632567997816924020) else
  (0,0)

def p26 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (80, 1886744471274868789354103038238837216913241942322078552554208477241134813816998362297857207813929159810720076726886545393445653309060943458492694080516357951228009510816) else
  if u=1 then (77, 900594104948983652333244649959203601136035340088560108580215982467518922575064974396690544948597120680524897441638336713821168240573563724600676494540344622309317) else
  if u=2 then (75, 54905613753277028622480568388636406435512446464692744784340401652530530903307690870267541283905086107218056086140218118046205355431985255424786864193340002562) else
  if u=3 then (72, 26280567322975322638296621188117004125230098483723546239156816673982267526283099875023091929279413095140091085045404798081040631288396766152871150146166) else
  if u=4 then (72, 26154460042808945091266379087625727407733138353674955400754404151053328707356895470051297031164802370485338730778793150029308679793219924167453583708016) else
  if u=5 then (69, 12579039983096709777570423946259499987642059530309065931466777402456603452815347461746808259368003622775962727062178323291254218358095166552672672) else
  if u=6 then (70, 1591861293282988993889145142490954215790214395043421961005459771893112440361181043540363670431939837076903717307316603821961372574682725447051059612) else
  (0,0)

def p27 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (79, 23773478833734566110863057602508770605181683204377839953717959291720325858096466059721435025816959422927454764064673057122841962205826628263296) else
  if u=1 then (73, 359108024292845171132337874013153624692086715554626208175512905476293673292951763368375012229893746196696057864531378855344242028683) else
  if u=2 then (72, 5519849126766253325984160988958324209897649570961704828854035994063728722962319031944409154218469801136565231844774524272221337838) else
  if u=3 then (75, 1453818353658629200269527877373513325889757583446388657115590658473575942024258884039448733600941440002741774050096252884664233309842046) else
  if u=4 then (74, 22689433365893479413435136168623251480413966583439540000603538449459106749106800170149305315217094190397487436632421419997794108995620) else
  if u=5 then (75, 1453857844737069943868861578558048702840749695914756658366036552174968829669637117751403094426019435175324376277997649273656356528294896) else
  (0,0)

def p28 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (78, 1206092081460639208505835821820750124451173900611141667585554254986472880601784684218205843245492213976864381888204992) else
  if u=1 then (80, 1359999277594975274352119237223087973832077031274864950030843648834684348451523732978290044262345667989470599346620454215) else
  if u=2 then (79, 40036385364841167623364363975939083562992461526831061518002202373506332068892002679178698377102914590066647420730277404) else
  if u=3 then (76, 1355687438811620310445552500665817370437666954453544607033989869256283332007761434884525337180273879520841150795650) else
  if u=4 then (79, 40120014697216572242131841455278225251798259802072786608615803877453664249839459517970749457156846099517797150454469924) else
  (0,0)

def p29 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (83, 4347790860533772188562030365504511109261117373265882720436058151049074672814925254282984354384167840) else
  if u=1 then (82, 271195962736918532420342309343203500167243566083437767160984868978440966258770921651245946811218795) else
  if u=2 then (76, 15996636874705681930396899063002003323629908602408055313185225820534003920431894694584215452) else
  if u=3 then (80, 1070049275855953833550990787798863016725033502521929908981692684655404427752114439738198932454222) else
  (0,0)

def p30 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (87, 1788499913163034754966225802701595832672246144675326237805470644564743508494432) else
  if u=1 then (87, 3175913288606340551238800240215175278135015304606065976993480172726849671171782) else
  if u=2 then (88, 14266379172116031420679681009993126057171488133131307657276128151227619291340154) else
  (0,0)

def p31 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (87, 5707419158449084559372114181313503650797636296555456) else
  if u=1 then (87, 12099594099937589415676046600630742982834177680302631) else
  (0,0)

def P (u : ℕ) : ℕ → ℕ × ℕ :=
  if u=0 then p0 else
  if u=1 then p1 else
  if u=2 then p2 else
  if u=3 then p3 else
  if u=4 then p4 else
  if u=5 then p5 else
  if u=6 then p6 else
  if u=7 then p7 else
  if u=8 then p8 else
  if u=9 then p9 else
  if u=10 then p10 else
  if u=11 then p11 else
  if u=12 then p12 else
  if u=13 then p13 else
  if u=14 then p14 else
  if u=15 then p15 else
  if u=16 then p16 else
  if u=17 then p17 else
  if u=18 then p18 else
  if u=19 then p19 else
  if u=20 then p20 else
  if u=21 then p21 else
  if u=22 then p22 else
  if u=23 then p23 else
  if u=24 then p24 else
  if u=25 then p25 else
  if u=26 then p26 else
  if u=27 then p27 else
  if u=28 then p28 else
  if u=29 then p29 else
  if u=30 then p30 else
  if u=31 then p31 else
  fun _ => (0,0)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass0 : lane 32 16 S T P 0 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass1 : lane 32 16 S T P 1 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass2 : lane 32 16 S T P 2 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass3 : lane 32 16 S T P 3 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass4 : lane 32 16 S T P 4 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass5 : lane 32 16 S T P 5 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass6 : lane 32 16 S T P 6 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass7 : lane 32 16 S T P 7 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass8 : lane 32 16 S T P 8 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass9 : lane 32 16 S T P 9 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass10 : lane 32 16 S T P 10 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass11 : lane 32 16 S T P 11 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass12 : lane 32 16 S T P 12 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass13 : lane 32 16 S T P 13 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass14 : lane 32 16 S T P 14 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass15 : lane 32 16 S T P 15 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass16 : lane 32 16 S T P 16 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass17 : lane 32 16 S T P 17 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass18 : lane 32 16 S T P 18 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass19 : lane 32 16 S T P 19 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass20 : lane 32 16 S T P 20 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass21 : lane 32 16 S T P 21 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass22 : lane 32 16 S T P 22 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass23 : lane 32 16 S T P 23 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass24 : lane 32 16 S T P 24 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass25 : lane 32 16 S T P 25 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass26 : lane 32 16 S T P 26 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass27 : lane 32 16 S T P 27 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass28 : lane 32 16 S T P 28 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass29 : lane 32 16 S T P 29 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass30 : lane 32 16 S T P 30 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass31 : lane 32 16 S T P 31 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass32 : lane 32 16 S T P 32 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem passed (y : Fin 33) : lane 32 16 S T P y.val = true := by
  fin_cases y
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
  · exact pass32

end Joint32

namespace Joint34
open JointCode

def S : ℕ := 412581579696000000000000000

def T (u : ℕ) : ℕ :=
  if u=17 then 254307801348106592057056800 else
  if u=24 then 821842386203096048357835840 else
  if u=25 then 278778280875338130385150080 else
  if u=26 then 3861506105331721361472877920 else
  if u=27 then 2187284066156199110830535520 else
  if u=28 then 32848187730963057084352612320 else
  if u=29 then 86888695482981449715715200 else
  if u=30 then 895577967761486918947587188640 else
  if u=31 then 3406056792910483165332690240 else
  if u=32 then 20039185002350593231212309369120 else
  if u=33 then 1881750430619663893340193679680 else
  0

def p0 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (117, 261097220353288126672938177679156097216474160531799358675930626577721004965061551319055087845201028077331632619286185306968537268474131532778862457334689222789685401814993174491859243474200121023453276969160081636877355300842950594172995187429417627659734370074717524032716502242299132891264980901415441447498657462272970656430576788850785219951850773167548446955760818385262250080620192186281270735753351903586190090473299284928595017194217815371861319151419335840047658708206933439293848646040638104206663437907059829536421782329979893164807474033501042330936915485455816243760417505475970315907725081725370922659687654113329462899593683219100792742648151347042991782103629041972595934717668022909643375049430170574797604677990971504373182160875057125556435136065834799514555803178838766373838944402757772999637814039763919150515146079781291290724377730003319015321733761146701472466485815206317436801492675799651538805477396419300062044981806278129028057408349327313013891453529963289468579829872640504606793250201053203954822831419771738235309401832476140571117754728229536066702290814866090258062133467509507873997929657629685159992772090188527324950997443528365611651223996601515456788869923130490806475891502451207350823040352) else
  (0,0)

def p1 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (111, 61049494103433552591669256161762349820751928670955117250572590588858268279488910740311014514283939999843971129313008845391054727343799565241389497064784359655044066909827373700730457176633352361714365421267913001117896297226612478585840754716476712938316435996119197252754210792256116602632764083069339169907210877371775012920721753707549783295363779150993121422350239548732648549278112167472819299874333440022365844797233360944062687116524712588948586266735407680119126653918338666825167499917138444959189658074088865461540764392554389318724465209759374212061129014394062626800485901691720671116222445144675107684456949744732989118124120178806124215266680995375063773997808495497329181687456889001835738586038313117414383939652357522628326283420664610585352986121160059854611940447420078445204006037706451280297644125989218125944766984205372909900482203376260857729108738820767278176309201750174702142907210461032771871703486870355962531569850507930632545303951960891783005662009641265312302064313293782545843440204082718889952581556634213266479930856913185873636625919942007798562146778456093821655631780381621843032538417510610552736) else
  if u=1 then (105, 2376762033197288968965939864537688828168706307066030445586647531105633502940203037487081241574240469742920954421253070391822066189921258242805723687467904507592478895484929667257291021395518237379690794234759931091264377728139733453333053968678153575871347116482414858851437652106435859996093915595825359481799429352543144028400975479227333006984672519549251342072716267693848295543644260950759319716737016720855142555845574204532602109129541651466959088111341037936021367001722523219507245708610144204130167705816930011781391193833017128342062201401505351780148556157454463206093872293426294470836415393353855730477744775240477470623673972971977573296347722388476114196709150105832003635449363345795042515843699987590553561981770483488314122401032408551859569476729691667778977851116606740467730740436550883631375187110815075499347265958741527251400908936425129459637887879722567392757719379789901869577411622499844209001426725005951813348867592300901360804165367131135755726483118228960268368517161400101365625241757516293405888354723941436455445761170281281469547866777968) else
  (0,0)

def p2 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (108, 36465642146524367205807617533447392267486085233591697813740378328585116420270398780791272619593921238056851951218756829067759862720891083329222216867920821718702159123046934130459698167209814742568381641756960072569994332553327235550652796513712892086540177583825289963409801618270186570181267455535582477936190568014672515933834241915224105942275575088721839477721180232005886376341289850074061023012644046850486357712718970400345992456048937243842348639235242575182681502955153651830375554416580911000695138885437720048708286027960860283273796170103385110048570840639524648170433777700766237063768647110161895764724970425079521696486742578529012910242299417491789795551031751222143052396882530234572005156518707056037911968919537227228681891563411510924128901086369866357971392468729297525496952337369178502540511415042040597215624393893643044400000181854935897716635624799305362697160330610523397997365859399010758584771213967280860345637014956922053879519132717167019117260428062222235950810242644543011445639715524440537173649725407233687034925964167052922384667075264) else
  if u=1 then (100, 1328046689011847953229738449059827032290008921009401221914018414605986007473857182597988338316009782131452396461567024572454486633325807839032568012962620538220491710486150463340568639495494142050822947917363594837779915497964843735806836934913137116711970948550531662927261597539716072510833773682664912777757563040234382315551573332899922839818126255012469281809524001790906919278522649603846519733797959566129883609010060309466866579360973930703016722450006182903763506024081405320029300781488009108198376410352313294232045618556016243626482016334317000115598542921292593323550490821566139769612352068672725697252580261819637272614708038861144052445366380806859579187702179027408803360451356969863796575609307966663501162848426708645123117963064607007705071320185914728608772368740070388329771150146316465000412265981217934668416383008595728013043608205188655083337492805494809023014088870333236765162752756480995275551390948054948533519845190532828298317418735775174357156450268311245235264) else
  if u=2 then (98, 33069355277883300604775075034243113728280396411914473595921952862328198615796287527259442284802104977159224520324610318597652467502406277444983827526621323032381224390852196700138128227951340845015416616977964590658053211658368733033662480179918350419872726316091373212279861708131863775718585056752422740798318498650434415645449088265886671879762799842858395783401216577586440028748705148847732295391171238760911291277737924826461973487749972079362477997551142206305762332502730137532178719194534685728099948893426570670815871699253094254808646681247965754357144100521331737738376407747268965935969261827527963417591491509774536158671630867226834505601697063368556981228971845764159082224528033433035567949049236772300005467105424842551249752254818165971044526965085351050996483088414680956648186962878422152793720325398884581574755856138742452823048858884400921360498861823643000280465637751666144721670453978982982714834515147149839096692727496150553676044461098464708992) else
  (0,0)

def p3 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (105, 1444572816820479978275471753701811281966162640478387214901075623000585965538962486396336297200065500524189472651243082234136764489340123423849187021662906622934716537865389499113294617135733422727160737005368442678828728842731682908874167601997064459897012282856770073968138147875326252606567759711799023757837225333468958514511460646874627293406255791832335255233178085931940075061737341121975453164204436737716833095774997035267625143853305398192534698300713136069722536837007395553603703031509301538985185701296714629042644733335370410385797771854038068824085512529965420851103842303691062716379696326845787537124255921191210558113469458167412861069088607481880789956920843913593578075139541573372094583084259963056938118905030524442086879313947513946504800940488771900422018432982017104687171626118863700998888012346030539578524726491622466508431339040352923715221974288012728205468240924965731070007231700694137680290102434659553973317820626398913463050994490354557700228086697641064497668275001493878169920) else
  if u=1 then (99, 230404012230384340654153193640745094106808892957976856293522401319841171984490524768919385389513242468965882627171442123032845031903830700631246282627410762597897714911356878876749564991462259297872417294267984031815953331162495533948473570459092751915219054110246838024796304165708701446381234885473443695870159450131698454167695016077755300263505270320619369986546968043883794148188607233515213138837346944533340480302466785718436932361483917027700605039226157085678087556029528110220250099657082810047620978903532055974842269953656674548684635020772439895572622666000130546561314431321653712290128409836984620000639885085078179424482651716839350996581003236972817938586296514182790766929624550405705257784086225989305569410717141564924815735529940984371105865709517218222240063436898202280820288033026160910021630058022246010044833783040121886474657403313833799552856507715203954993221714173073076476203143005512465828033284983881290935482501224691545) else
  if u=2 then (92, 8393260066709069822188547005919942370752488035009098070642030323739143804851635572277395957886285731072911039551480838140153404794246228368301802006648076133429939299217215395719089843089462244994264825106292030032917292128896879829020393509061702304624242058493846844170584578519925824645410156588194506138843349205369275024890930657790081116722223704552029129916914337310024374515774864389407022162299271551666054798921326258506785380544893782889656260510438427886812579091815395151765141312711940196981527004105817848778837894106843729543301307271576509267353589101900307760365889316628426854811670057415050806863010627895002840196943297568358570260674416548100733795374153972906184246596386922856688286048040288303494394185929858494878545347065749123753081214314526136225319372972512184467173890527920570962634249662295806770027834850855665049364599596876800962400448016414840722896) else
  if u=3 then (90, 446957367841209267623912430217075876316095305817666348518804460794348395372661319353465661898191350183246505358008839466802832202421893659207734590219809803469213616758105033285192199077842341900422118210539772680475527950192386962056215996718956743235377995290592659673516098203604189962763148669319180917355105424937752218133269699240741560866470155928555413695574166346723099656254369412608627381028198050343037140675740164836566634447361858100734209047073217608476856784971390711422822045518167117357287505613275028334531570305468305481293158318619614995861736644351723479636583577411593119720335980918858408642343825419288114556733898102848531634200515611183206863368439022061249185075364408055264839245165023125015698752134881521105491823186225906257502142087128453190701497827225432797481203093532527402537218747036614719483777847612798642562430373399994011805) else
  (0,0)

def p4 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (102, 3591079028757446974577184374415635565934796185669493275862983032184946258398507103793961454486928082176949596577012160967338903759238754817140413519419368438723108878658313001167753993958328237335024953292931574304782703965536117561974444762286883926437322749411827151277646333097447809542885869694567710646319064978841963374002832616575147661388273663470996786949961613748284623320177842762744125401402857373456411922953377474518107828802735008224746487045561718647204874481641558279861640783029440246911423925803635938945637099907818657884320039834992937288996619742371579214279128702558443689032137826079448328707346328248922154554381675649562811549935220474396214059094739976531473087099521748829120406551169294550104970253163758430174783096761498792184471175118174173868261816697269782037052487883008743811084284638681105988419630845669159816356996146730911360726904960831445710159663573012931836154604219888804741061716975977154109375949926726272) else
  if u=1 then (94, 8043806931244458889679424955758757362599966483090623335132361025371426695338583395917030279911842690047472479938349229781875235144745753423155151467125393541769248939891382173942985020629731982242371752429862262111656943625516204312776288831081721530690484649376249290615872129080694136896220854627047989570594517652702881888427098331789158677106341125001983724278499902844905131447745035822407860116286743793434160262596570955783808739821008532999335740863312610204271905809768186604313616870486608420234775452073178245027199382603439132595961733208636391947032167285522079636434132999485256489446118435973775487613719704700480494404274728840314713467526648905335522981620061761146365086880896511084005988403725886397760535802274533999092373069535635637890004897319753196549836870523391627564944573589643837481107921162708506215152560309356499995761452297398515364200343155112) else
  if u=2 then (88, 75478897500882279302123282838390290672711277353065907325536530360946336404037896842800816213660410964126736322102625913295994723847500718973629469511823409658932098168744910347710381535919011656687919945504118356478431670791903226730745999875891946451613287415615524313982712481712402249860628976286662057009435768295743047898832740423162759957710292773339215922472632627054178822012862807080525531963273454136508947415798476668530061472123156053297138952120214830071445777461397380382532887989020793095353987198457471243864716277837175444263365623528929287146399191664837180157789531011287035357103326299048438362823478486928965859631717290318031025776354666251392656577293252069998707069277363172005621181197612540513808458798787333549307860198210627650739776362832207552041179043340264973297512292867523007197977579408) else
  if u=3 then (87, 41162476730844601062557444804805184464623143256156667573818065105497498629870566708215339036431458088124103865887192524644078433308991089394008903431119752860123760598646584231133904609158576909011088947212191563411958159362315968392232816542261168792353991820560974208585133602812074891385655008901089703325972672589289303530604221985908254475707597570635264840572374321762030409797481946813267978335252088520783963599782951413536581724239661934623184468551041459030569253422125464765266788919189050882392404775424371569247313348946250023401167500330158655510184390035681137556321608410966194994331762822875848110640689096611828110516890117273893892005628611251611412518392606953529345517498627674099599726624903257176587196490341340405204313658140921103141762486188383209240843360892562325971554917655618981477) else
  if u=4 then (86, 28213997250422398642232363312158914705639675262010769882250491404971526004260246213748117505056510320779606246360464176239030798189949247036832484850834215176144057160779763057803473591091306626125824071579357761837570500785630900647663018016199321425327626758931429255383513103766485713798416979756994425595003997340862180605121530347986648383927528892702312341667162992241524271858480968192599195052277244212222678978894056491783830967816799416690181011125028577791016842699946878992554243252268437604612450855928287652301486671591149397160505967088245622009951679719148685190095495299002336159828815382155372347264963595680153760992913449121604139254121658566948421357125225636532044598855323905566348506183986068731908797685570914660418176785854336625963706653322109657902931332310261151129985804632) else
  (0,0)

def p5 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (98, 533427502358173515464074766983303079139706541270117186419163522670274571999833092960655195290152197545476664054957218712319888062251246284567513584055236527855666718765637892346841009384809732276448473403566424566656040673119285356452460457932593052016879467776419665589822008776087429549528486594508558017794598574080724995196532723024543577983875882273899709664603855911590204065185387434682265696033688783463991208043500459523144624393088353163659332682633864009973227172200265216802122953588467043549476075421527755261951583120256560060423215343377747798611790590664048835523825167815898489280980238643505981849377915388908026847098819065104795468234868288618743950904671339306350319662065416429060625456711207045833476164893008566882272468578229962659775768586962470988761816375673720101190900597678605797837575355647078332718696024285417366968889989263167457431669572958968537120) else
  if u=1 then (92, 346948084590657477813573283380627724954456404267648244569671506145068521306752314552467114339948484225160111654458359054737732229037357043524622870983238274975096807784107596415513517030712086172917596042397159262433621372113182849487236598868426721426439193295226318144152615552102800637733960162045953607941499458904154608487901504831836298506432660900977379478183546649467714446431204052093506084947651522330852931271314288146631394346163219444170342193718444368141871876673252534215385322135128309596924010758723145559632525985010334016405533851934050114311046087036864280532183102012760101159924511391268517602085586329055365080958217875667091642036768391890455336271612091643056526060118815524912438882215445832512975398624599837610594970005314446139368553145032063107044512500135783879106864353001833710408901480299590365600) else
  if u=2 then (87, 241495516693310810439996056430350359472941307547888427270827936549400519342808581055134320712538214747106247533386368429036435857397719646401344891005531366091243120070810995635258480965680932545106005226381611394673960272210799910192019304029152308033947571947409457442322793276886697720250444370835500537132963204818323003111475080045012828462508167063947327721638345652021903342573013601074190716622896898433469569279031826539967289622254720797854857473516725942636971994512083035961569068481791148278380044839862926682229460454453712932330804238956666800463946728342134485222219081800369400673632411801327276702531921574613736488085467086467546091827931474002357157323022703831653218970718023836549586059770127476032087672379578784291888329464679135518848794083079151997711373782646) else
  if u=3 then (83, 187943457330937322165926260075862462364570994550206676688947725357928883873800281896425430958079051957192292187645505715222517710545464834907180064112497305743027922442515245621878863372604776530150986013454342250130168848649949719493945319177487416249078473069455709448434527818902980864306733999234617494493992611139207270221465478329659099124703289355599669390511866722066631719830474330238619459752734430692022106577582611063648577881236967831612790974314122635170167052546417506826422846586819883171878967468641319449824313541851386433191901003283052192285660020643521450167634355393856229778989165828741829113716636382302608403876587601762035592912722690509545196661111980571435407905923072121831380683601348471842850904694936886499475961537161) else
  if u=4 then (77, 126680943828389136899777852793363159015732601044399367026485405908366366043229985137901215426006978882262775079767022228006880789479193513972907207405553516755618930864049521345512974852665107154724681039403828261794667403734448238912119560987733234831605821497393033150807595296465198164075054688454603830116884823614161533062541258145009601719352255215359663435053735028854490781263904193897616226651559802501491091211226175354243792523782665737401965080549120744536800407779135979113344741887358617291103253768538844095911834809899796572094960674631558759805871065741678335794563507916936126244200112382264174660419756504156026362688613489149855806146915189966058073214344171687727668735500638) else
  if u=5 then (78, 20642210912293599696551500160291346328656259428434761371752405904735942998069175092891845694497761352443949949572750628592428160360453431265003523501151937847711328462644991702550034574719161188375732023597124330840681003675649170176387762769878747578165189484145361939425746809378859363913462798483504510364688286691151669969001867091480101299381628036895748028808744073577537348406938800495332204449129654455410768013010132052020770091925663608660162008260177442610317813172049687353326063177764701440624965319331459403526814964979152585733758902502850031151046098488735387079829408001003526465822122471383883903200055616800965237796142251468443304684945792825246847684424310074354108949012154133820700) else
  (0,0)

def p6 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (97, 3135531871282516268703708374186988493190874600638588978956069314775899900077476938461718171434563593008057934772550148632496566119718977906509722506860237124810246231086961562898504236763309155256440841676162644710967198754758958021939636482403954912890795203390597775985485308120874485227855533793040734596057714618497288674169924278399526884913930413852528435706225123846484000737046229025735979312893128663055731721305459308747959789262415861687256373711649535601545400306562734844456939853104767337178876081135980125533473066804993268045813899000238642327164920633716002026972394894512643490849187346743979165216150328739180553909918662785531008821443943067089755379822504488901118436315389541326457407198980835540853664108376243790685028131942656607543622656475013381001270870416829614988668230651183028688172504563619035344280213655606246816) else
  if u=1 then (89, 454065418636229523072378534714202805112087923166284616428651085900227377366276774173657100627404828238030552485261622516052887762941615025635459507854845003233967925596972135804468311406323220725353427506463428457036648602141246575742701714539758783457035677969404520983980901618984378678917329762492499373340803194157746795795767097091365123742752611590474642166285925109316062876389557704753738615182185752333849948637011595202778917561137494914795728884626239083211239827074104292315643014719583559661630750585617092471726397285851126364084082449296075850481431434766348136382297761311255093173213584718922166093948705819237383217959412201989411048790046688035022314204338630578386494983973931240230035504363198045889399802876849041848850998560766701973119132172682597122236) else
  if u=2 then (86, 2933302901874244090411429834600450502079473209068630237280361912120177939999418121708721067724189787183880007442760386463435272334680626798748551656720576446324390087275937212031618799949946148921503933474456114375968270797116524866473718116084060985891428741381656032438614134233507716721254130682276843495423520475747977928272354955194674889389688428533515582650700013698401838605609381537488872340058040317763938818020420285965392438652338202252703998336735200126745840250394407625470775330209124944340575091213386033740747567558531870871816069446542068364971068985507181447082062862919784187058157756372767640849548935434801281331514464987131671399867827062023312150693434157782092855741747462615941503531973185610132577372998659243396579576306112) else
  if u=3 then (83, 19090955541132690242911358028083152270211684807575346856669824684585563180182581094200592021996464445426919916317755392995703563036946268886988373239937180692164457377491208486799278239350570749473426103425840516900487627945944329568723068706039102734435391496823127531691832596468797216021525013194138677582589714701940162546346575352798351351718883641736216121581493405269814817924842900040732554579213359612037797113997907047004773859677097101468007226647649013837978186399585490249044102753036222054720069153585642162297796104253572322561343601421969125701246552125194369145935399682620535251142785388535183215982987213894950050176922225667612671332946942121699675979652471603081933639400588124220576135838900907208277129) else
  if u=4 then (76, 1481580166828939032440265550387869319286083814618198788382045608198516607332759389006554139790882810517220508907133416652196634916429311879525122606734833998996199597071255707845489560161729739608289638878762691354363257787431523412795129096233319419499033973729536351291168663451959407966848240310599812776820633728459818630075389214529959606564054841849036636678131167688401431273833337839035792254551749062369827891054394819051934318130520073302164489103036421683652172969371565790582693746161336416044109745844151027280206111350682813381617152251160268583464738904931621553236867118431142073631434374491624762434615933577573542739688751580144134883699098598072) else
  if u=5 then (72, 20134663494146990223425964478671506148164548497238661570951815500284565600953648791437445115638665585218665524792418655083861793047800729115622958266808839494403048062502466907990073879036501639210406615048854364107954373836559347826543843177095191420114001440434840574094960977275546720337124404163895740675508055820036571536049535813503218213529058867411539120444944297420608980363328538642521649409240406335106972673568415205291908052029497900120036573643735251265778287420235075109937293561939044862625156431162343219699269312836358221221767410570088712989051944669330900234962797946839432528784341083725394287704577714537732) else
  if u=6 then (75, 4375136344364359841508619844214055242792605631456684006297693884392492859877756479500112641627132603726168278315373896529164154490459781328000577264769945175031873623680202099548556606412218188035915546286940927796858441038669230529900675054122380182425988006317696164364363030666569351210527910017400350438213256300370334367859094827108251850949819011680663077830004957097562670263640076558620521501487019478102866500488100189716191808891957828192284468252153609091736348956470162605118430562071392457680494691850798324373817699181355798677418443434163312602633474120592032907999549894733178657893747888724979016314814021128731177971177796688585922752484) else
  (0,0)

def p7 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (89, 734010423890814609648785191102196361114003197928562612892477772318339459749659091622897273649750881302102350530532593259937939326658635782955364570223238233222749243566130263207177723388922015288993408253842237914583835059889519414654427903922948233058993957664509427604506057500120719209539140661838423390698254689097666974234685573912808170452821423931693487142505401142811927513149337908985772348253554396278543816554779003613959903724136608909031176163841665433094945994741167294608289845442801705916658397071182268643070613069343245797803133091483205220899248212024350617652649541370747760110528761142792886396101935688324187687074134973421053730739643653703127855131344550234224850993900610743089281656515285003096395253879797595228689592394080) else
  if u=1 then (87, 10190246283469737221711858016322243063927427342217698974525274334198095282002044344707833540515816167367056243964013326473929274705099504190188720296074632653585206405766217523153563044500169924328960158244709080090549337524403609092760960409288352120376034145414517218343516504957867992074956407320749066009881405694285688358689094117310645318164489610945584218641774821286236293821968447491307249310894860999864111574484482621160712731237757658825054440204764587712773416206909689560502371307230443620193726470472551280743930886534095337896877216997418560836123030177960582018702295283697241244908005929479137097469871544573295956202221400214895080362541493508063301903995251305210167217317666575547737934855387741207909246609830140) else
  if u=2 then (81, 27313976622691103294393169463509941151826099089235411211872357444993981475847012152572228789848161724196203188434230151423533176904251402689323927790322780003023336472780261799681105173913026451727023365917916335650510285681100458613469423574118630109190891864089377033896787480082369553261780272881497238008124126574849773676812498396545822907224860651543308211469284392765265675748626238156699318444439386207306651317722281641670234905284751099007591760693434920583843638347184086928724097773400706102434983554940531532709684056340727561683576588588211986655522998209681811022084727939050071920838608088688087788937264877038860920460625381851815372481889145008876587662807007427645) else
  if u=3 then (79, 376613501568382306609094681998575943399511141098391163299804650834344975006095524330938911358403030243264190729918430584191656531996916785095699570779048592364910110503398415875047691331520939530736793844422372685245359102625701776566180115500168621132971908559507782633107216883535529212047657875221653777468633400486463402100119183184045073447389541420419793072909295036867670586424353878369216567523952975322820434073361388397898496626395266889542487530571161330548409526033536217172681615680030874636280404906384843081009930405254668489426666297287225577693824642251048968264978026403675517090944258135644556809418113458952564692815390421561636332800600999167075) else
  if u=4 then (75, 72312716195160034242237612835708620413119417012003912676534088993232722787922419021673831099756149057936827724758193202904332682353654143364161388071323110881866401993277334661795915459379129573652542790026928788579618789043937075100872518011097268357823196995337648694533949851649559812687965083536794239781408511073790376151407916035464123739906433882874613696807577734912012089132194115716870144900468908053532384969989623598148986109713280272057665711559108637008569212595311795257662363716297027927616304694553447530024445439839688041920335753099038640386898069804995465533893163834408453938499638973316545193020502782072316705) else
  if u=5 then (74, 272909429274635258091804468820145972118135749148279362901849720528014914560949325035375176692140563267270932064396730091590520651258422327345332440348692694326172042728387514798232838213707522495721844660718882008505958662299508112906324766768710286870825651032415412720188639597507288308945830559122161038766678232507946465142918814658113694647588102183026610093154063788629237934590308335838349008969211980852305580694477194035168939122960387080067678780427146986476571492986853515347014305242427194623803789470139077053979197247543247928987947511984700842350797148585047996416037089407121306775432122741924681925672976095) else
  if u=6 then (68, 678169230251026336694047841298182407690622699607038149683776008130290103939392031872935012948106761253640245959838008060704862287414332491618496957214496309364605858869942197864560844635707636123544009512129645355768343398237333595005485071366393675731073670712780093915959639231015085101282497195482564516259396387265787274433460168180585175954862465692461937170028612455362614118231918320274433310465178729012073800570950630317299804611757815067317167516581689972474703620498483345323317617023470575290951215215182407586049688853901770411619190566331676564303619305187709) else
  if u=7 then (69, 294074309564726107283563739737503869126368013445615684327990421934114838931769007864785356667639451323927815985362313431431080155146837304437679102441332731851136332011209493289493335777879763548104805904903664859834686369267501036906848004983902328410974181833866985704558071127711576781589964186152414652150360518482664981468961826100831353448100186379872211086495539406056843784623069758016616159482775196873952677132030338820371343029697077759667675057100118015225874942970041119053314766055644309531663327660886514096116574804337875560326392786437333526824761513383578899024845) else
  (0,0)

def p8 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (93, 384840400642495845686093953738737795305048777533522997228834044796556981940259291399100348258507007577427417454378460269806581182963844169410406602890695062968790038803233853037477692412506601240263804098503387276268744262172104035540680551624415107451421074341203866817269681950655769586062139529581724381360832645490944378732583389806094510965092727455598278144432519720046586050005729610041939942069165091531781240300736743070931855984338235385658344584387816465224492407939996159320234381335877623952998583502349315376034909693392330226045576231062728864303649927875111932052305756820058255495985484445661734687151623798426143657128118180138305635889636802821026154368794030502599528422675278717935073255367401474277978147241331399617528334019582708992) else
  if u=1 then (85, 3652972941383652240835500019131366634507689988196977847710280216267398070043676846243276115013170992628237834041232334450204761483017316338751031277373069398660462222988753485144802026761330971914779088161162170038772932302061793644538537164255838647254863838054047083000793574143588307609564187799635382764875615459536402765849545931432101291825263924802361392640232887124638588889401248897651415898401763979048429243650113159378421982142969538538502857983517838290892262018060566212223619004021128770809298543946610975771759876419256839439058145434253675911096230187187340256569509791064829336398684114155441716741094643210685103791194977351670426827251140552881364743500843584542365459792) else
  if u=2 then (82, 1512152598647879996625839443246775407268946219427034191309041669157788754180042202994684620768066680108505584721718270970571674985009067575989326142406343749364669140282093407375577509674804296351517137132307057032706837729085002593009495988195640804669560831904210751225165900910275353703873007311233070496854040691115273130539080792951927106186929164180049613136893553823445833764054835058201530504153517314643238227679730153922078296670558393984935109349879286759526882355061644524841965443904407852920423547695876431180018940931422160709296787611244552644647985207889936494724392500860120923025234580285525415169401500417724896425620913653493907082405776498691312) else
  if u=3 then (78, 4663146190473129209937603584226348478672334149597591935956083892810229656046126658016772214045019871937646590864205176357807023117512912216264142340373793724750649827915217557475968555673798689011793884457212267631838702105255163327346162325876492157237757506246641232277674171680947113800914507282259463980896449935714563233286807894958639585596293934076323174900545055857410393771602837016690608552376933804649699097582179237829004949103574623872887146979255555920871077237270007033373727022088103932634166303633404387089231409017444793893336795167604858404824053705855588017477449184356069182278915094312479075909901603542912227417) else
  if u=4 then (75, 1916336359530511846692663072985871170481872694469080222128833634389285757271860965472377972058103686313564319596443013266183575614876487169923965349683844213161973910913939508134237685051588525279829512440782505550906392212908966771011232500300628916654676737010679947794486850587535610945682479230598261576934287312579213746310728734702263300046061306952807388281768815818370968497446370816166518964044227029235140195526396838785005007467931515477894318833736337298932686873671456231577288703169373537794794347752286299000309842568505676919264260650124791153643283407789191951245343822419193518997736425601092) else
  if u=5 then (72, 819660492365444784423179205064585014988347157709888212087813940266151268298533205301954171265135544484511645101369275261796755657350919441426171110886916665193754353398380083480734059313496044494110312275551206143405958358878361751010927968324269443971424911968646923412768146877438816085236663275594383239542042381293270810972059156781850961458049443058833698332917069881272325208784508386001091116076151333062262590595624408545875080169887659519232807235565718683928367045529839873393594669654555546742500195785770001280637711483125743613832981465032584975304048392285785738233676466) else
  if u=6 then (71, 5640328662797031665033626360826980504947512296335583415760134225120137478011522682225008983687614642484460893083967084448875633543440417097594389412285373202068500070418778136472916728515144626166039220387728911648968413683599545121504626286710634521138036576750413833698156289319218270143956152996149657161375620395069144421323486711776813693462629412690412375841056022105278263622081665978075613780503788844144552367698574569638121818473737937630625995196424717770805415568913076507908247191763006042634417962421018230694152188460239681266209264086250591825226830871391713452) else
  if u=7 then (68, 2680847568635791230380412794922680324383698606389829387228349979672278200737175885144126913832394796417506077211941798952237549102508102403016311327313768500710155693618157212790041397854321429770902166980223501292438174505233970949941917132741621348121489441286220730218733527328539431391152010950368243839683144371047036665339612972575364019669782282372846048285172221983974828114162812791670666256949440265620740638598734519494185622813634544827434702144825702574185410117375078973438545576896641693176839201538719461645790359084867997484476318929341) else
  if u=8 then (68, 711231023389546093264645443824073341807836895294056499525271031295288542558014540470955219166078970748229866825731342197900842338296640407062831895210652935708371867926986669478611566602176555351890564155043067023785103918558804961656973438765423157739650269654768601587154413603106798139101255963548798162124015635881793798955224268762998608727087288401417040407982018967241454058728371641983540239516489576962001517413252055991126632827131221229273420884059084725518247159695620081465474503798622261548225285480178840020704467393500995732861214999496) else
  (0,0)

def p9 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (89, 1915919582548311621031460098261833673647766098825108828361243861866815961199587875802484219164700239872469519941857741917952932055841390612773498821183248525683330469676506045011730661997880448791044748366187369070559628148023352456713704348445725444158579525787766698338079443043570862887201461751360911610606725992670059428600193728875955171332043950531221956748679363046903234244793820883040611433060080692096266998552997965882741780004683848258898777738593616592111178326112559530906818183140976597759441024973716115099224204915442039855361520476739219373335151407911617749460615792843979947963923975152158601002748616019979509938381365651227502668015671328022747559946883583350780464581571328) else
  if u=1 then (84, 1407681888213118322359267768411258333375103015551223859635408201029403518049748387754173893901802788549321011784793594240331820628825666596810008362663944159300592832666948185878049296545613360380015409930705865030031500111395086800337946976744772077285581218329023776043170220385312385035429159242143781179688814979875077120225470200256613781937777449102547077500369722849187230567852973984397508218886572306883769545311553306186147109127972294754194079254209842129269114848771732701724232044583834135783095934840319862352599863059046640621588431818141510523412502435582982997511465303106206278244181088356628824297260603163787186501528196024326074041073788) else
  if u=2 then (81, 4656455998209088275650095573361248761985852072366558578516200711109416541053492738568164986531247139774281778259320562570347163132537133250914692129459924814269798094501117015287543554888970837286391730706811195669503148561398276586957411642337455534958567266314916673242670066715249947098148449454483974135191106150810993392045329609660916190365430870546944587253765641143383702109541374683291407783939224808812811042362207649664041348513424012740761319196004286114863262292100628780496310687950102216082019375957895189225067105869045831031230471692526603705924620117284753696115970118396077806649195317161719906472170675068003352568) else
  if u=3 then (78, 15413103469987869413386740871714262238503127802483473757163151259367614182562591501651051464717432895317988203291140536325347921898381907311634491862204403683260253406551170561549844983694832486090253034472834669824839975578091843467408068969476262873968671620830098726214686986642609798687892735280017153237056316651255880898268554120198859027545313558678941925161411684676689808377809454274498480560214421716382500886293379116629322261439306753601127854371874242685676164709320636852453129940122979744193806147295962729951438229594433228343153164827163428412503829981728791326386652936994871501903187842642980) else
  if u=4 then (73, 11316509656258947079759173734079260153646906226982260147585660504385921173174521104266710941247254626499728827186766846627412461351830126115201597298961435758724671001583340172344440119852087297266568846241908258200998771366623925304454400216830083330566456086000345205926355396995058485583782027066461335188819803903149399002887873761561832950081361296191885987927258500213749117209079293713566884287877697708359254673892694292803023702980796629967156169097077786374652736654075025161480397579236860705897905939162183463003650782228479038157454925398089242712412590562408) else
  if u=5 then (71, 2518532313251661974084452653658143587785096123801091670525632061110691439227179422563539395102538090198548979565098442597110027814799446528010206345381255210904179651436779447203015458679081890075806405554630051052775748956451732487589698004507546631789496762096804114463449380692156746419304381455084968429200648732879047039659090037978616483694097138411262494023870332022813719223562872418542142840807578563762768677963664077620056609538730562438708327781861643720153130768856382137338662778665488406469983959139779466766663401012453142981804559545012276) else
  if u=6 then (67, 117786563017246542129021958215977137251966289096368278303520321921840388679639110250627976555354246462462769511678512160554861431235867128486340819392270338543442248531998531236556856941460250108627309174422427872256352278794656337966994518874997317369993364964755934993166966816054149538035678570219759588103100512673855341408102998191467237218209893070498037832059283086934935800855452306224436940478321436215255037944318775522408256512254511743143144946802454621664967440476097311894200189511394854269137060166017426739696) else
  if u=7 then (68, 8360694271182300318046699276763337661051507804473103829930804162756510333458316637343276755953106578125309621045011683151605093667671233932189787332336491993215992797246061319020610079617352219839389505463246050075204427823746573240630045441943351374501559002331292532628125066372711023571647681043445531097304600727831888308254114219091822262910950993295983040569257788260924390192601289718048543907287330501584431073987025671580262420029192211119584448080878544355188807823500962625920851666699735670788754110105114615374605056088) else
  if u=8 then (66, 1570441633293105062193679346867462960148078806055359589605275215100038811715269380693587255756649260177461935499007106810425817995606619792848180908407774753120295853055438377360401725092281262689016485465365993692156019242635148435803248924811843068642225302976898014682066507913524793649501011746145814246584458960065266963285935575124119597359459619447496058323337840109900041564159767081238554739224483964330213103051443829245544026255457364840083363528622155295318405334701662949752727297888805722196047272958800) else
  if u=9 then (65, 11648009458329865147902022342910645583784936640835667341275739551475304238736897094512501523122167403982453665992482723073546476709857978125364696300612499924877041402547534607632731679605082330635670438204073418762263287222277395514428172088440517801202864624824417170483808850140357151897574269004275079852072752414427212703556946107660868900735164223304584271233465080140920300032588511208629091671482521701323940430820628567882755493773734256090719012751803177495232644095297806600476957668271812271447488) else
  (0,0)

def p10 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (91, 3485042553676739253942643567222727966373042812361926055307836836828394051953801006414657696115640939416988231037394768138776704979114003365555354610942001084824898758399112636796388678844800864100055534954692579188799014741818296527694334635206101566078692210014912131199764158163232373741405310557662724909420049488022423782810222177095969420031818273696313079959032637519111021166043193876791201597933862243375433481502694979055234721309231720752968231685787522358630460850290686493337991258549523021876370305243277210290175891965769349512508581111039336298558220174611692461235846845143211491565482469252440035746663303307108700341070947698920996253791438147917284746348808227646656) else
  if u=1 then (83, 2168954161149810283563670768496073011229803048479274293477631709577959189649943809688689306577386658146115893852412542002544823197988072467252390941371454501618618398074778138815608809186426103889972653706819623445940381051320017311324845787274936184042544824427789620791904697843086798323424187523284524600812663970183189306568425810458685276994359678057360957470415632695659368745922344885338145078459194040595118039546487779934768255499710051152483318785174802172633702749017416769434623023013222396320648887035815137450167506539445830257926825220131029090057945936454338450310726719896487924417884962235470824210138191640) else
  if u=2 then (80, 57411348700650663435514465856341151131990170181535678315335683847767721347498038177544812014638741365630511903680121824255706656371150740235639805949961647616034302053900838769058060112196816575839072559857305750545086938180636120395583224716139054314773097647893296359474958223082921916945630324100630191607082582359395824698492831199841262798071098490595512838502957850660097161242653557062274255561590420361241181530809493525375483856008788648873041680024987145979261233566364025957542970915756811753566889288036943800766859176975583090711777581903432476695240934429886772529040657851471843322154920) else
  if u=3 then (71, 1062385435643217305601633350655015265396292359123496189517186448371847131579018576613881520965626586956129836256790710540718667881085767707186472098426339535112684372507135354273909465518953304243738900921922560643080755806886997647859817970243502032957292824838209025269809851367873870120344216230371581479923826252076736123337643909351155654470282723918601982384134544129543481629037367706527063979387660643343828424666131049502159562817779664089090516283119988980709473788291237436835016623129204783394294302735379873691700750313549) else
  if u=4 then (72, 35682018867248901377883975969126972147556850189150535083908144709943020092128041118454566117981593770957364522700616082036835019059522656698278961488974021020226529659420523106325961377078921474803431774749238099851768995853671088961897321589342761120009046114182563546536992093596047407712158547302107417182658414209895027911175053097104766632856359968630209918426883928755374820614542724442865070601643971539081695480441463248152690093255607271225079952942385065775623650850771717385481053322849071036270968842814681440540573873826609432808) else
  if u=5 then (70, 31800618939666161732684485635256062746964984076761541972626259928801714067970190119040507864751694041216783465165298882756380122089681929053534792486954132516252107387080129840002545537406577497763023463148198161605670014077241934097976308145173391724959282180381723714394577527961252900078318920434484324420471208821561879326483836222256649768363162398880539574919390237142485262490547419504636745152496510158271157604834572818583140327871092752798993924745342734930755603450046719441187664091319958005973864487584451059024766) else
  if u=6 then (70, 31471572998083325778071197406270649043938173108691644205273627054193288211213033410769725645451047599973714082132644066119077286542130523374802744807312081233407022629947120089847379400301842987515300130560252959984440653211797588020748385333094466378105799795879723014629078392663863943536984960385945422684776817502444915217131131559375608138728073819019807125644445062733489203962158208758910718504379619977465803291792182386386408506050541054575205664391370668711199660420948763741113376467550509803864078830049688452293868) else
  if u=7 then (66, 25885409614669870061261189179113003072801413785125297553888009970373612585017104813840598375440487683906151350205549259309594906489559567360392153011054402523722133586345838285321535959412166705025741279225339881164192139518847124921330526537142971929860551683428228770389688357912005019961291790324616824116454570778480062580466833031701028886875525853099356101289767876108169271960124369181210612077398069528876937768386959753887258668013630817794783342717468077872446029358848275365713361297761) else
  if u=8 then (68, 27299407417115390608254579708216598420945875853958742279838196601948515789557292349040765777351384517517260496478608257960353697545280969281473427280714855877141934011870879963202079830032848305398240749744088250899947330059914914019644630941487864397344299473828044136554222073140363400105618540357595472637466699524699571612965630431243248905562027230475752526818482923205975780197383862814641658466511318832652428177723164906565686412379561324097465031346248175638524181381966592234717588477444344576329958128) else
  if u=9 then (65, 853145335507172300329632213707025423309248536153275582311051018449794714328727848001435723069784910704570679733088741262093955659165233445876471660859370771525197658159841673663064734613985514178822689652906921511423238150375723881805455887630845965518612710522541838048867935499346880916809217071801525069303496104376995497662108709991851205395861251384495542792512913359048754747319974567286844169506988293262037857928374069681117551625947725114543383008779169435251024721254490283285124) else
  if u=10 then (63, 1122920764870502680670559721580620943599417041417814684421956594085538501402873898142029049689509068405995685498489223624218758959516444281170333838539550736857080029308258881094447295849256763976066912784414556150175539648594750419787559788687956296820902545002397537912944847460448916652649085050697842977397968458433613097612929840467064498822051942233822020108149510733485184172474799645540599016974266532720495266962239632182299606464083658105642894673365453530460446168) else
  (0,0)

def p11 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (86, 1058954803273085000484659694215664386484835533195283036315004380364131718234606321915529227656889190950429742419713639308410945508237254064694068584679601210127681156360030787322746059544411735816759783874625597298847256817666257767506007267284912837684222008772756048397846233973662313210264483385624518791224130978594266904530021632930990635133823923257448865606815266570563380217516790876012804413135425648906013849789898994868161034125645560290786491931492746566583627394903288632499924205938094942025137501222678577787135705055912373345217700053723793102204931932778830784316879897616464630895061051383945436704145920) else
  if u=1 then (81, 796686005486607383302616532331613232120458349694962559570137001558724297154453368889337924068693994126027647059906471340062858541639511091405573556708319397780483485058541334303605992275846536072094786111386648981064546692221909316998557908981140995895917189236706195443534894859886309721037534008243745926487448958017540288951890294203015660036179188333861480796651549615796762601787154529052855590430671989006281115892826082136859523016347796122452150138900684438407961261051017080075614424257685181935672023388946419327445587584099041610126541278534715954668137295019126125557859520) else
  if u=2 then (77, 10054020723834023045287809360430345761926094882907323511723685345321187242998667855106747485134438253002504545797278301493652700384536947932977720339822368166794550169159746246091879552433342987642074428405093808306718391996855390665491423975157020090106322703814765435975583137383184363091717251410236449424467754299298260831669635457694098092024606681076990685169729868408747426917880898437335065346052163336089396966448080682788155267049742513451591748143961624116315247775093571826129812621713233942061930358025959786903144180589322593991566288747148320) else
  if u=3 then (75, 35725425535169286445228746719084141127204094977872514228654074079494690710724603464757894356885517988702453961877941908054137420297975569058314725409772673217221363079202124726076330904618915919003391581610875347635915360305279941544152149166071273919455473620782284808913695693487498509801230563987353345766292624399567709928604751673279479073895750752539733956920695518892349916448046920308257368049238789370806660395350063655246379379374695260482135784756725020351203498997819024077366356365232723729863070139917963812297364645836352911615) else
  if u=4 then (69, 1602004174289986119163313546063504068312849849917486501552315546735573008367354189005006379063835911450552474366303727835841451505863855169906425526550791539455781277623410538157970602359296597549921309080196464208856485484157080503644117263566477476385502027593060611401647676174125294827778512063892140726891055648893672474062529390761285466099507785696993086463740178431707380742794370009325826225444685565791945916852540956626277799121675060141041114682761727439420573238076715602398952173244440) else
  if u=5 then (71, 450911961829076683638375671527311399254126587800496268310278070767850412640886136100135333167608080984797086988504394330258162136497432503929890355901096576378694005700674419430898394393113266455490032731173196943607329690348457210780553443509049586294944721743047693797482354690554583747644656047317904855710289016464211656497346941759525167744860613690173007937439219463587092222798397616998688942852946496824311305165979389850507627439449244553841130195621722189311412228974354260324663985602259890528488260230) else
  if u=6 then (67, 5690874078014076140695219807738789790561708781905797766220540357582212631389064163919414549455262921331433626367478866338197760505788517442512795445422670880750895863647971104721932904130930645887216699267293282433023540015053798856993869758963051333334698749255940021395493129437396630366143647988465655914357759552356237165509326471752433252815999873300455114137073605502096093382562522840861290921510459151752366384146532608783748638666483182838861742357131905570433741134608509120) else
  if u=7 then (68, 95486385434375858022361551875484584893439091303830983241367429303364599797563056158360645829278320861718311493065906328390661971915571221584143441405064942676944622953237936464442151812896580874970201074357753572671185315373123049303386786143116115414202046238317940471099581101252002601332516218213010724010834462177212911953189667275768301505363501152265651209531676384774687512142900391867900203655758155497531234992161562345444965983124510537823936048575852247776970155532739017071384172) else
  if u=8 then (64, 1204346959368492592519794112154237931092021263565941210950891191643879146792371239865868786423403976833487698459477868353294550005752609561752666513151030876930320985298356908768826886687897559257864607230446427054660561070049462466622879018882448254776365926923774436008365095839031579801153684351587023639272187453305570027645994873187018426921434127625424295457783543909800639704024056901213997793835905453276790642846315404042373193651578332946885893087354392) else
  if u=9 then (65, 20238833129293863281015320927043725694293001005471945796954767272035538341346315312475788404489710258098271993327589650027264959941831804034485529196953557574966054653978300612508742478449631539030681927441708384477695597258716579028198491008404520523188975879592947534604517494000069501032186009235410026881272783928396462946034620467933660289662207268835063893181014000938353487055675491450701381332044361402981168305849069210318743564535289921876140516651255614661640) else
  if u=10 then (63, 72953914436303360651721642565233110412846096217464370372469181517822376169055655789657460931285987808491082484510222099895156389539436187498859516642063081740029134674244310763458929199566363875855834817251902363311229146496473280688853330970103910553801064978623857789323924877943526626081286016399612223909708418096375678358612280810517153097166933500918801583426157987572847181216537202842705869652745703558628046725972836677569630368319924345520110544) else
  (0,0)

def p12 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (84, 194506357893224935976928479105634237037049523597123898918265703132731937089757351070158628130450453276707093723050852456330229477791416687052449568726737392014623034176675041838864551673985946610046589172034830533208522109266263170692745355083425959079899548014005973804520853806418848047444264455239356646480843657117443457500061702015857650225817693373261757012811198181483469840688364301478697404563369727860958994288404493901094682804672749744393986227076915222467864180387472920338209338066292831550108454128570048689292854932221170232999758693959429151481531453928852523057984) else
  if u=1 then (79, 4682584004673925298944949600682996421898818813801054595099859792943908417814412002530240572032433663529295696674690059699260638068432611923083381261102770689020455287910874761035065142566936797895739117469037510380488164637703034910295579760441295454735525622549108872396352324027245445630156228648478908713436967451007678690789317708311327327809225035444156467359645371546884642696596651055581448113205204436519704033903936755461787013408265499823917055635296178991079394410896166986596154375394016452284230218171756719427405943705050779329429872) else
  if u=2 then (75, 945493985074573630991866550827147329699492926487797300001499020771717836905454884629084640201721183729475254414365560209265556057940092879522929234613741394293958583051898711802131134755370543853456138461925521525214630787249800627575664100306797878680267383283628584369140924288897345143715847709013322697591600707349530799170221868577391845723032150619419908756848559464883440625773356015748296320866793474437040960706503061018728539153979973708822954401021624440490250118389579665194490134089205743009041898207102272) else
  if u=3 then (69, 2711319084517266540925645557773261685362820031394398395706646097632949195751777595700699566241939159722430330405177412471452963356729985036091493736142323791111416683206894015166596825862210570008680840629932493492367396806752537718542562106257673323853376086603900269998045973606437098868717596948498334234327935643621602710802484407214896623907980836865204925099720092092928187106420685480101423156113143052203419646519223870468177177123763363133537487442811083221957708977172) else
  if u=4 then (69, 2713791383146736394495988107831672326332918598075192376872982411412360154454616596402748643318257833370142392812759224567579326377573313731285436011311550377225839306316038231351744954770115255340830381849553651740031437120087119001199694257398837025999881106598603129576758912191217551707788134377407911770234232436623248924582161285004104754561449346721634157311068532083247981254798319079254790497829888168791083980726716888173527954410442731033673478725314201855629730665732) else
  if u=5 then (68, 323509781069839257935619872768196836724034720214060799061320564247249262990014986922003554746151775343670675619700558083220664381812516283721689859918728409752409187071340784571664544291218009931618891090225959352110392892713679522631945527767079161973164864899981036282554907141472471371623545822173124054413410895227509961459564059294435713756095076800686530470632619517297046954610541815367085811202512545751918540261656115371071129091537396264867921529198932483351894) else
  if u=6 then (66, 4597070473892820272618859370129329149218130700746511369073508849260345619688096708734853713822753962203745705812192828972026082622722474829610031405325096634904607708810579411808649492019467163972280489714349481468877919594741655211672577061269712674262002251181360590849527980473753728880836722533927308636253011467994619846555173371665995641861924929539211559113638218084840152345296618107524146067356376270602051085251562373074165283305327920219147864492) else
  if u=7 then (63, 7787394973273294188220337038582904992142364077234667130417239818440833141065556560520909590705242791409082194057685676586027944020549934380025338274474533769112275805405528386207500295671614248343471425964417024347932974707269027423090757734814478780089842607732793686099720530876168936493197489182625211704170672436927189298956168428893134685799967002596603803136473794278110622498042411524638153414467869155941273326126270371256797807) else
  if u=8 then (65, 547856901578703211671125930707612292569647586879502912024731442691278375365849159021342134398906405558554829566641060988564780909264865832571301184782147508167532779473136611550761728733794853407385979569046528428013928051916429972216274304603599910121421405624784652897698316736608944359615011045486904592640536118213984928554295688937507797517245285466909637414264029149971634334397580291358241746329856657211128253856877703146676482749659624982832) else
  if u=9 then (62, 927426743363198059077044528919575592295618993664225990154318587048454179850580886855689457822573122310581908133960018389881181551097998545240766675366747607069064340591751060071088406708097136738434925151943601811786064847023885890053013869356840614734398926198735016420280779967993040044403475262213777958965898249554472952443847536048247086487169736044044025926668545375381918478758857286819504297410547645680241123966654925012) else
  if u=10 then (62, 930673070759511669864769218075604833641264059705960075971799585897490180388191713941650211777670695124132491304570053388616215046840236526826018901472035521731202821125230675939416418536935492202089811357211033000384269868486749935204409910538438031078036426429522368375152456702022242912081527770716328501993401011312189690795094103717211382447849052597121438344772829682573339731829543512396985356008788401398988914886901176208) else
  (0,0)

def p13 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (84, 10055473749274945133767421286126664426597412046543101145291487771066432544787234701901190878803356932127810309713911582030648893704374706896549494831577263465445810023048837978671199041025307274526857768401345496026881288290547936895604382347335937196375180013923143701948193223842444312562994841571026815899693123520099650238504796422604561985609242182849763396703977843651507268669596422305752758727699932411500219376406869489309696897235363716024526150225096604742962198114124325079638435292974143154271754373066758749163589502902933595750102378003153376) else
  if u=1 then (79, 7746349270380911843289733315842842087218033225875544642780454448462458437784569210235556977288095335634601735778086506766075236011688415412194431772658718065786742284860211263786724171890040780237196984459466867088573015715042076359132697482812662989467906319126508647754126546812509122030887746059226855473663252002213259789776043125078376704699119748204376700784048000952097681034791102340264739659818710949961605185756290679361489724947608983866460367980070732105062840263649144968987376161214573850002125071129487190656) else
  if u=2 then (71, 80902272663412121178123776749063792956955573649035984324421582092141143641530226921719165666752248816262495258609061932052641529821937888908083307935724748424542264657035329938754102633140750913855888968730055122096476713219360761173139705556021403107047465114486519250100088472511809389887573973314433013365145367179470341953447554082396201590107857584213923658671220049456590729886811043346653185149157153922051593451014237936666127915637662755857000526828911348358176) else
  if u=3 then (74, 5967639715473869718631182938858132864712040950999587526955798052549025927223633169231495670441992600106222750379794741230076490203793023614268649185233063375852498767224767307669248789485512325640906018764792343309667093468907015818357989631252419230191590601759779635961515906870024776307234674941172893888220617503465865846132729955872707609989556748905855251808948174257289162854026225675962571496171622906320799191679482750385674959147188868917092443027365717941785779700513443969970345) else
  if u=4 then (69, 4597543891090306152163418473261118871592287047243171434591076451844706423123250228377880688260458596940568724953518394876398497762654775454969887044382154971230753314983846210161157669407438392131180968017191539957935840504048598809056108421424220577137495788488448899277530981965163647064349474364728183767124820968178431368651247237532207073679109956976714572918766215402918272941109022512636214369416870003572795392489893801722214368491694453136949047888) else
  if u=5 then (69, 4597332696928653696218163896732301457045685894459497396856452746204985979019720264687497460527651445891855402998213417236015965974329765376070535626917178790507809879680932914097965412453187107532330182327657468536558732814803379429087034546632425787096213770724852901165804713781224268971210616144063643293101677911816724217693847913135243681075165390776343640505016288018238938335765132157598383221309892564835406456755337460690118254926357933340675365028) else
  if u=6 then (66, 62305089631735494217393222400775649120966746571112305149401943584825476522405832391847378171192346758075075810351850928799749533371731792156006586016493115911497602731015610291020611541307008368441543654082451900209895302726416613058120956898892238176451217066777721795088211450247988395755140464402106361138655805257880167289757509195108893363384748348342102232289296598649716377243137635670629052243095371393030318234738881626884800200) else
  if u=7 then (66, 62305181440873846055696112376182250078361752667679805960218939798882139667003473149685447025405343042523382397134498699222184429596642127414651890009019215206457360275225331206594801093894929061649399326538244894311342893583160779799196248931176084491576277498240352862834453504833018997689036973137714232598436833564384800107629237928959656270523735426816993374011115542655520932273119100307664005115011020627626895104686453355120803110) else
  if u=8 then (62, 201330421832087570889374330702170738388811818051504263807515868866217551545072765385693946172468794621804207739896089442237515331222450680909669550443375457650217914395063305033755488333941178976689849753926522628646928936918741593400491640487567284193581321104141819540663470988151166219286961960638055443721851085454251165971517749809455560925043333023148276476388722900315787101949279006428036761885705688440) else
  if u=9 then (64, 3541837952939921053681718813849845856984303313746521725295226182833009933424842339994333480036704172663663705553185015543431608088915949550358418138732879097196236255081022332276593342255475055912623601095458265288890326496194596510993059339884926800330139977235818630461518855081452882494560763971862828855287153851328602592204865300848061286737397099393734590200452899403501026005985404318580072794417763996545563751017056) else
  if u=10 then (63, 844952638249925170619674253493052372354257696760709982445254867915172609894222759300413227562326368131857206797450848425171394582473336865016365307781228288267313931329317877869449983063995870919731242144993174885862151321912773857617130292787886678485654490773676130552926632803631113138122422959623472615937801457762994327815480948620552037811876136289227018954434524750307557816111104317162264840189062039672714960) else
  (0,0)

def p14 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (83, 247886221417188026206423129584934739186880156836324595808445223377848862610841255474337716453636395931246884829999194521847181683900755145427689116615533696035452294840461785178828618738160671386969124301287047583584989896919292921457053319766918548748108688385729784384970813844345476301991181550853964086569011645653679224520680406819284285316721245220598722017865465160783438424125436743006123633708755028998006101835518671015553552579518485944068456936095925182169812401728848068454749032640373956748822351325479000397344) else
  if u=1 then (77, 2913864097649572930880527408260929365648525638555605032069633630570226050199984900437838746511242299704373806570122772427210753118326066197005830746250824760042233261973175655275321648192756409206723749589128691350280984826541573230963546117540758963059158971950113175166513110642629062596026038948186262613064232763029845756191140313487944872893683040268718082313472473297680406505863072406309376194578488319753147317726569963127103661132848826536931982454432047722412824918057952880656) else
  if u=2 then (75, 662535899583835412184487059668678333427299379499497329399207284760589948281851792745796095349640387866116195813715868017023842025503678369380877040124048757371436233880319729056301509115714733696673549126004097634101254988267789882514642783878527251830408396775637281763533491375353926616049541374636704811974141417273731931669201852740248308171873500369962200314638880159609249733959949374496434173268562439337399472180097113612257215426880388742353353806447363344354704864) else
  if u=3 then (68, 3717003310660178500413634944722203609102988601248864140896703334250657759806161084715848012023415697325646638612654318300897642898977662005521651211144208791816747822591987758562733797894644446661490970379692651195821141141044685198149525887950274137966184435960042132349165916786268773841145458162390885411191648164275694578186706064083520272249549801465986455690260794376227192976940270571558905030365119485438508474190972535188) else
  if u=4 then (67, 1770569629075620382877210959924955247475843087185551000249631101464501790544591825752268382202421317760027727213371242556755874003726412973112500018912445931532422143134014060750505125167361268470060047667463738899116191786736243206408861091782492555991000030101868569799306755831817109648055150766972770929365985130108955665873167841896298533656441819604227898430325748625293657946803071606048417251792411232817697927599024) else
  if u=5 then (65, 402609169995399714836522163664684226660402329158021959714602423467871108573109486412376897938419476300169134337037663922671661712099372704216734410857218962497958687214723292866125967668135911962457011494892841597995751321461703703584311035654147262512572190165714476176116530828279476470041439243109808701929857198750559317674031098408612365689309712408110702502115264955599292294340612280603705787953663622426) else
  if u=6 then (66, 844379066064300430062162185912677332471788210736132932581750205838157877532806251299088694685170929576093937104428720309248003838414877134621344799160439136635019202520720381014088602484422712975381576079814147607471420908606807120054779983283273916029900559232775240781268356627321455235879861007920999351041234407772618073100004047865339317275565685662109757566145245635211689606244403159146865182492761037810137592) else
  if u=7 then (65, 402645289600441387846151434464205056993624557398779311986344599499426797921081082130783455742888211054150740547928254617368793213221492585559951252432173650611651896706126690823491579945486709521532735819055397866928721635735335272076849408496483276030898457512472052282767467754426904544866032557146961529329717506024554848886767513656122165952289509325578423927075069697164340332454407926942446217524302232161) else
  if u=8 then (64, 191999534774120392081933146217569801686243595651065217679311530800632735135184380289421785706162003176163928378129022950755410408324569742176047789334789475035167574337221455098977190867302309423799232743940557166926526961624730354027858014466282806691773139969120728330655087152915055100529100707453497499578294087266644421809316952757292931142931238372933824357113071158469176855020104017094164755874808) else
  if u=9 then (60, 9926241346200578443102158519359020072995078563242487990986265702197646022272470595450496117527156130005132632831154802728859693833697929237840556053855376582335817960269273450750998552058005586595239687708100068028357041516585702392575379826662619730207017712613875100723296043309191151742314533337174683008010762267346813741494344420797994428315935890711475843438582774716351988) else
  if u=10 then (62, 43675544813480757661977258689295200941396691727486088688725451895819049647704867201075813005855089764980110201887290936754084198417554610843761661310471341544059838496809047187557613001860451722496915115276593702510829118543794864964464799200722365630592987924038980688062976577592053227165955290190325563907843534572183679497758748713390412299699461819375607041659123751995885354589364435984) else
  (0,0)

def p15 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (81, 23310662349108728506651721628094016788373905913391156817145976733534131377403087914980358972150894769743561768560995952545925772685877726866695307914893493731059785655165036825099048933193685310875470394558760561210921393630366582279212659950268901648596066008962556575825091822889770714456051106864486261658140041935488925344297622574731052240641243966465951141247172752908958348910034613913191463451398653318916704892189662569058564664903994500158318153524523720485871026782711133562720) else
  if u=1 then (78, 20218988823455089647490450751617601187743549317824948021401278941532944986709595519227566111642097556833447504957852484790635333511559303247766435696969337490578153367159073657740212132426779786105726566176140273822612935743030001038714633198917808280325404264055767267759622075326758980918507095034614592752301526256072077723885328640117411218390918096489403728702477648478174937839916802230042917530228742877980924158794906782538333534847500780895275072796191533878240) else
  if u=2 then (74, 16725389030296369233484773399667366180879436054130709213545242348390076153423910408810494812896243650221783613271183869466620074366478439690403845923903246615129843075370596968240043113671303263115851352290561935319245806849942994447567462734760206824122387056399800284585186514071039568637361044842180751128815062144279752353039645606604266375406825097657784342143992905398248759049611492613578323850002699203032684357520624668326373644017298080) else
  if u=3 then (75, 17537314893472258747522922570207217562722981322987351356825196668634557588671064891025588541147742116068633755093096238261050655244162482564564320662672551676451830196110478955617970133539618618606710730038755357141141207304232273495101537273627465980126224544956267389840477313767544294288653607838395463800834496291974352219244270658058969845797830640491680301245540187637588735280152394900581564590396374521188649001186115005811512401251473321248240) else
  if u=4 then (66, 11444555674396575645011993928230715533771532716550845178198954202072146736588287738353043141626487818929906370681467261506631263079575662750647519679232206869232638473675764308554769032445603490607374526028194010672202113090523165383329626798316846586026686805300354743528021779561295189793801801248744655461853950409186914312987511239991851516962058902067953963384652406423936044890303706498243560) else
  if u=5 then (67, 11999210999943660607951113162481015515144589304876603645799877203447223801046097483924565525736562807864455706528964836941094658845250937844698607567523205800642726356892154641700074384088681671186908774948343524609472686405510803753219836761121311473888630787807103172883592558124433206713665874793318761240347019096461518700805534976109671999121482735243841594928325339594141520633041334490167431825640) else
  if u=6 then (64, 10409541151421170222249403957393138447762082956278571716687099759059938839346951201413935065637628759612681523859066347306471147530445221483636298426807804781435022289073835733305889108779515867239893933753156228477779167503354610805345427068533529796612112626626419243177885558700880907323994338818601146248956830197640835055671388381647619501867776240372724520775720590276200135506960) else
  if u=7 then (65, 10913427320571794235213235077459235724679674053693938998226152494865014442167947020679448205765039072834919210223012569432732143160395784435816324040636626405258990805257718985294389698183472822496401620204905972498362326422075269697543813830262746708047050763991907284867344197586555451890924980875821850881584863643775276086315177615937032626671856291536286138174359995813312057603680093170) else
  if u=8 then (63, 9925684643820009971571244269739403041737196743688399938417454047791472217549022547102573841913715298123791432455310205205488275078021948482324429121828800742774250105776966064885173056673473501822860793372538974332026825659947772523410772495497739126963388832888849235762256744121050583925296469072802120169042967693291470431334122884173948710970725950867115088408546297198237240) else
  if u=9 then (63, 9925374745249729376276274811369636304726895636230076738344072042746311123382535205520786221776498084231178191090295880480467009707244864258667565395082012669122368873005411231162679847476094447572044831020444057038186289271014057733741878756304559133328063826467000699720763598025192758185359666743972017955759433890049532745026876328821196136112120206952865511390147178809510520) else
  if u=10 then (63, 9927989005788424672128074521250129151413808673831202126595157187211118834056645687335041996792247259128716919996924025407297717569557467751035272922781280143606321857789128256039650406145063079805032160195622538579406727523534066200986589970284835149400715414104332358891273316539394078267653079079022704491330083372616280641504973542598845660976695740285965133661030081865564336) else
  (0,0)

def p16 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (82, 5054793092716026048014317426672820167052553691018943500589847645065532711185964044091328746921586695532335858213039301257506630285050363455181781946388512292985427666945829459570023818047719524610582760642359886795787650304446369975501174650540150652264118364836907087690430530644690827334473529226127659277373381889347228315729030997428823212841864124090539646713806004589872191181281016287283783034291484936951931294748781835799558823638955697908666971405113289497152) else
  if u=1 then (81, 9641252592850479411798984897388498036979319997215053742995848120365380002414117144827280041131006715279458392726710903462653631689511705232625922187645152397691175970179711847458749251101369121044576422996538239575024701956124882397118257729793492588215991385079510365820442190599338855313404995358201028729308527704015558461546226060365418555364953651693607523576228749349669514983878830119793335351774682324906566324234375025459014140479613381187136260164607552) else
  if u=2 then (76, 243379813825469470894970007507540333795533961404130857884195869302185811891021852785889505777866434327740116786252072846199444611150029113892454307884677161521957648155031851368560634739543697888062735452189356993145290105500272629192951346720991656777765843462708887671732704157566045867676094098570678797625012173028746508202274811617792553117305956470732053748040242811054005336023124712143471660637493577695291188512741149498353792) else
  if u=3 then (72, 3221099165420258643674158258290181314386205807567788093453706817952369641835855264016759359642536353243779608610054449692340302561427612608473349226319912388632243819036795781544330271537456609298334670876086561904228380221690197041377158669284474489685127203414263968439925030581031327278806023488421283556763319023120117276425389388714242934205326586501731016011049938358254215372418988032339527743756711705567) else
  if u=4 then (70, 11718344900711707057382836879678336656502827278534283498352864068149849895991284272719297267343926979438321990262576562077381966673081698113220523624713664652332336819283298268599827395203192005648381178591043413316308660602037104584363285072986904446710773985010457361223288684269251319657129857787811206498011919335375215631832344167480962819519786201156588058400542603772826169830545397441900273672) else
  if u=5 then (66, 155089182671657584146599590733092550950239551464724951522798516302117390276716070693398230651008182268542873366807330861861317024070662011873419526749459555579173995270903464287181105586498001769494280094512538917691207794321272860107736821465768914415511623162318580484008327585575625369226735722383634032250167072596788265665383248772401507605507272623701120157418564372649982) else
  if u=6 then (65, 295840614978295942100763489054157408507473164283381007875930293855387640264418817713650433738978989999699555501899428472388395889398233495260431648098225061162699465838064240297815880076141055273603528299569332582613149409439334950049497949431417018761480851143624722523464933215827291321628310570531787599631493620286558653174373768397235502760861106580729707762728764232) else
  if u=7 then (61, 3915397696025354334725406206825841422881238204034705815501291841444645310371019953339168364500015619246364819130857017524769055669927708009566943796098619598618751822785270844428768928086266691985944234934072795373872521767212514752344338588760959489557842490518627301360196495295627008571583286405461044783089549332899867388005684815202330426534147) else
  if u=8 then (63, 1076161442360629849161675673295609486466353864078832967336006017858418337014336161377198158045335837582931160251576110355755336108315783726557865520945971972463895135574374902409714017116273911826730238657028876949595664794683197970103997913344778286180718620043364766630327637040753891533458709251673326568828279745846539899107416916393023232695023910641130632) else
  if u=9 then (61, 3915015526681516117260584019515422378025572636377162223562657732211903313656941122310509009980946723592259360987136505099014279238488904720691438076021120260231730025915714026050443890394468620577221621927991313597405900625704389905517639674951566301757328999525698992910458042291156989067324173265507791892987354810002611389616450879387481480945532) else
  if u=10 then (62, 2052749130439178851457070335402554086060711409011855920616087522385529890142222761788692582184472650545733580882443005715721519886779002677608560398262846457702844202094031558717929505850838573221269267886508313628593461521398107807802584130919390149796112545643317128815023677839671113746163441573675456338402447140349024433988831565266451707966747765656) else
  (0,0)

def p17 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (88, 339221247030465332981840968022639959249702759520615682648796903674114432423102294593358866646508303137776898432117510663125851562690507150040783872618321730893026997507635837838925937115837739707413618315082070817432340664108738325542816979110045267489154592941131746582980704053141043558475367178671303962905538954919789948552125970705759416634044407781874623533594499719006075907659607775450584204794872067589427689929348581525935980928540761451906926311048513574155806370976) else
  if u=1 then (83, 274020942102523039271941704069257726536229382657811833830676808908391932636521228343179604221040004437769689526748679428575305512671397024138508171328786192118360544683478856445229951212375236930911569439245526332026654314403936781920497408818187936633771681400917751328279408512311171841187802693242054328049739491740940024374348287362957890329392806886220241962171604698757508364757023796787408302325175749999637312474939584703536487946155607115944) else
  if u=2 then (80, 15211201512272622185155261777883347332723322829595761107189031508149995651685222985494437225000841022325151055231686435241307844971372692023325302697673144248488141355196726547299448356272739116947959176089624521864365336949127666223509076708814621192418781298738874083664846685405787010738468343615370132909629459079667088999470938969095849371761634182840354101861534585758431372217288983406227009599921896403260092261025220403863720) else
  if u=3 then (76, 3221124941132645046311611180976271871992701293432812174115782057192892447455700274343196002613152619480928699193886960426255508752342157308679274248499659477106295738750323269745978897263908636409424883668008580970708683932784476704656393920641695063469609034562681386453641475208915839105518233894524820001368482718301364825532459510186358380779081672731664327040322276991704799045508248283600148978777094370326) else
  if u=4 then (69, 37859589001585480384442229948107346250872796244262657970774997922846044221177401064021686720434697248688363737152707513334080900141848016356933625876884556091362317915974733503244246375812458947738614385339111041469704069518381143905652279954732846308165323309802391855903661731504239561562729347303106587238520166674417509704504464143068796483587796823092996766555169411792) else
  if u=5 then (69, 37866925945816472689434209978858553240008709903360814125898503383164665016735128589205618336900794427288093725403334140345986693060496680240519677328991867067443323297260652176696491744825766029116073261437392751223611750846213889150114641306440321616150716032225046774822692642758621072114648327372549709715710679780918894350252777506653959676340625691022615644298362365878) else
  if u=6 then (69, 37859308140704168348333765919049776970585005379699564478326170816721019587167897511409864904211777080198437559072287833470314910302356740683065260853934532819187802661566122900994890810014167535569913871925247194576583970341333724949699667448170948521716419758104978329484273027306724109185760554157614464794495186967673415004983545731079919740221622604712505455453855144488) else
  if u=7 then (69, 37871274497164486298720309261885647857679771320060271710590410026799562967784817190924755008350477348441947605686915223632459070386113930552514773528068098210736371163788080389336022392055511807739697745620791017385745794715109009676254058586935947253846729584170154775405587962753499179734595348118119831081338517418517575196961039878348423213505239401652821458577111371229) else
  if u=8 then (68, 144348523920101950370182312734040662710005140674782956836364371315437677695919412431468202481985628456934381668198209434062317653541320212781776187414247831165753701951198780098899537822772807370149251696973622897555184648753220949702031999604989182527821290593760634154738573822007443551710030334586523572448388936527935349318252033552467678866681550256859605640401016) else
  if u=9 then (68, 144562547708339812262744211055610553340384442769733945901435443535834463362266009525284077555753689459652849660723220089722812421591232228171185578472644845871988155721690690751979060885228359712858588189281925564774144671253519269660960278179581802042068757225194896860438199369129106062943142023668114081562572608435747288523437462829330292187875963502217261574667380) else
  if u=10 then (67, 549797623880345444517570352094744115150594887011860327764429363622092418611390393376620687104199688053213569510828348389535269941919254492515063223060088481633074384330108948388491478281672406287709478141218897413132541137823770398212126861762025159978401638125040599680003059569317830778066633879451483827703941311937267809801823215205517424146267403348147318384) else
  if u=11 then (67, 552334569776739950403226572379057459691820674651989017120796012366986278992065376486442168815274790594558567435817426127668321117659794468223024691958058924079092862102767149102704961066347381651564189974466008705006456645995794665335659361752998867641116452160455218250997336799781172714187727671926119408876309309668893492472975387523100290847826638307820659016) else
  if u=12 then (66, 2091036868879466042974731417180257108003690293666138451610866152599894107814974584223863760734981943597172562869222324609402634845484655764396235888897622328288323669240328773614325191579105558954583739129069801652299576838249216622200391483921026950656941417025755979511668657648157610006594785802424924738278603480323524935160188764156423369341474561411944) else
  if u=13 then (66, 2113780335852700955378277883723280441115987359548664409060393013086844490112985388959301293841350348478335151702336111472325035861069191983559122166439700608197835175866648724073928112559891849317181413415615040073650897102022548638218497996817600936503916665218497949101289597981832955978045015118450848988468828552234690633499775710792978205078530391283024) else
  if u=14 then (66, 2100938927461255832219640394120238763077817708068958990771967228939296594522725522925394799873989612927460347130767647362833271390035835572338452173306892533586865737646443712446562229740150227951293394266625510285443205288709228515682203400088251926794142789176540831250332427967441726092117690343785409620049385474246786688851471487047237857374886891990512) else
  if u=15 then (66, 2110882963621175408003307043038003706320665219394560728126579479979655994137541369234196054262523299227718517328033997119109190378755766503094673104607124383779172965851919720852358266170218533105336341560367145894725287900858454993707023249713703188194451016726158804811628994843586155029814557267114592534597922135258996787523547784660251286856659968044680) else
  if u=16 then (66, 2075090831148082774796244440235993948960212064243935256339602867073731377969540340072345609342563501299480147708091749177916935185414773117145828033576203920267365623944223398559500695352257040026625914556945967160596210212722101436242503609675630313254639876042509928862386548210294875986946219820221497793076777007547854807754478012030493895376366866002232) else
  if u=17 then (66, 2101865168015838698523401386108091002612128403771152575674035001980126088345279680123573021892596768145065600838967873538691276366980761634854140077594294419434926541503209041293555312346719082297974757325676564567657143491732103085954399902700744832852157573726905964367601878010223163687705087211795128971065168928505635351900683253023264105456701922695104) else
  (0,0)

def p18 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (82, 216164227585128709083126960117218908469392760342580250231049501097185961617324606868817885243829711799102054316502673921534583027842050469346827627863742513974982894074728656917737910163194647429716034974578634494801063518493108246092325023380842155315715507545414473859918159295235305252308648086712503531121718029316417944723754671275220316746916959561704179881835575850400582999183706727740723156182918742893953141632) else
  if u=1 then (80, 12582410428292597495961687006505401426920506354132607997706475627354125042927299020204230092622447606994090849246846930694327804289869989855431890502549854079694005825958586362317375961275134874030656266015218654327355484258393289004066917297824390306581967841838661588026409011718966712102242308308026772258995543913640249025417219168531440535786846854698149695459236378759137994761057389477062541046764232736) else
  if u=2 then (75, 325246665708263953746857918265360953024318072612839467026003680974130467310371961430137174751738803887267590633759296759811628463910252851560448902019268968227543022220578721577237958423170804986983162260498630604751492216876019961090421531859448977626878752785129750945899113807094695604811636127185726335609094855679133853146874581339241491466881567787462031211068422288901272188864) else
  if u=3 then (72, 144439066985222850307751083297965825370089409190403585269594438739688851526964331155183622142095624087929496100098185998706258979022763919232520632768194590002445728324696289731063989355262157776822091385574611205174228508690288707289697024652061903188514294921724944339357553636811620762768157432016820502888216746489458372215287975876066375562654892878881606499713606) else
  if u=4 then (70, 8407421202663226158568181231111556030625356452892474890180177936393875071223633476470185904925607824034579159493618992699229656573078103462102169578830510509846787643078113720036135315717337936664487264369830051997165485704172306979327992656674344022686464148072856335818194560722773260103241239860467030009201033129464798750465841869370496626276539408589152) else
  if u=5 then (67, 3733675719066341505331694690301088907351169679880990099627448307474764507784363450287228050039452540914411703728014501633023413820489703335472603462253331961762351490680890106232651386964871761668445062737423897045924906941455787446579912855598311230161927115796571294522058851577573366927290548715364201966194088166528181816823743089349850594) else
  if u=6 then (66, 28484169673078785542145593364312041305028931071449179894538476310390157588264031621680978139068193868213620916638749171602975507147538428404597404417367299144186612086994553918585454014329181366682439274825224759785912257247182421615595175345740342923982227073955073784886473698644349417805272909927674213354986168839881508389405991045432) else
  if u=7 then (63, 12649842968747933223499999520636012596153051090551844625947416151375387426930503125913859844815751278326809800007950708627442067822810651373803418723875995605670400248178317046860435249859306211508712270885916257142412936375948849439543122299586481642513785886668927413796996729029921589176363778589735701330849941850083804) else
  if u=8 then (64, 1658074269905314731551574704501844202360466503323593139980280597941698557753690324140515790573047694677751375637199631381434078914778819424265389076194753068292067449863508264422722675650588931411502255064693926045275215799674501083123086637459400694051000916294703944479547224464398261450811057195893510548060168913543769799216) else
  if u=9 then (63, 12650151682685369830311410949806067227927373829986916784906751912176823765515610893278707056504619841140558334940073217955420356403981703200712842725923695376289958268934878486301099331872546231146614960563272843593007019540781529939691988963712604907011493133014381018834655633078453163710063982560480790312924943445440944) else
  if u=10 then (65, 217325826698739454964476006133965337158401412087519693892660903787567782783224818386270761128699810225543883820040967255362879561769608637241627402370278262433864539062454347766575471252837549838922062639258124662964331218821539094880598219112209929489680166972469260266700530781950185198403657066194762902720378537705753259966760664) else
  (0,0)

def p19 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (81, 682107384043826937043949403551195470619346984383941897049433887371807868286223829136985773704042764831825585766534659178799916295762657802235189605400552230428142431625199214573208501695776792186709042540879644362624377506910066756223967649609645293532515409091588444419724575804936496818858052007818964226483560452852954540389505519599635051502702154571484120024344488860139123684980243040) else
  if u=1 then (76, 564234923188303174973340916526582541621046873142887542264222775066428116185788781767098882086496246451006547050955513137464038095785903154798142373141208697361602815368693449127419868442094836538846806139877993129092261174968058109117279796872354634793950885373765783840890223215230171496774925503082917027472285106543576779363334704109416926294546650322478544524208) else
  if u=2 then (71, 466599142243051160787307149487834503039729732127132221194083359336353578055261381859262063912390287094457539471993905113237389951770878482490961128625792840489456809021409956778616737715254082499778269422438266584062431166165414534545695283195023369795219938248766195726487356681394299870374670089000258064891741433740412851554979190805021600) else
  if u=3 then (74, 131366815125976467118735917834861162247366743301127279906843148177642254778750936929974880620452053094350053455436922369832690824649326268066192243803350947002039753181581709418560825896395863707135833463114219184227049887281032781227844687814533939093434151409296748429725952247219229086180965917266997720408704197254161411390186448124158939185213658129955) else
  if u=4 then (68, 1658046180318458307700589019910774478873787734159267199697250953539932261526339724237831736184955674173480724295827560231285152087256664588008492798530247400148897842451517010335269311865696862436640371119651804228927278911383418457101116254501361170322302174244314933336369696956054172238656347765994519915255109295812156553488) else
  if u=5 then (69, 108664601901284294258063173974204660551747757482685416573174413280597353991232404499406540650158363545114923373076932355839654065034690008530334765125237882073304528441390244987830240522965447214897293951461834668851830556064835463484607645877672099558637196424844572268026389615875067824317484241349215705158739408612952138116550630) else
  if u=6 then (67, 25299792768761541907725201412258025166408478250914622199470038067715690959347596801828435460965264579471839069740438729906172326747832047675811099716068675684317209190774613262668849405437499485618861258194493029652586982378096863077198582119003048377942135196848708400342374864274131965129435535380462752429244705159239680) else
  if u=7 then (65, 5890724362744251748898395904813530826705054864788423924838457753920343693395175375974684260562719135779727890595352942043121298625202563772879256474397580654138935703980342736075867671773672023257841053080872042778657901773905559352612473942064426146534050714596596388076101258074062087181910462587507437513557465) else
  if u=8 then (66, 386052113153630142134805522526429511439500715959185903189214981111638757077587238251633323675721637161195345086530617116954215443735747065370462059540185159048178613244540946807155805630852341366501045092332600058561825634062260066088084298785130699180535278947186926373396721169615486497330811237884475653359470342920) else
  if u=9 then (66, 386053619797018769845181393209200261903821046894053655854232057042636060473846964828389760930229477600560698512551714523610019558694188846690135236967125931139603861835455162131858887612825095877403393048710103383561451884372407176939384098567947326843474174668235558535566727117155929382237804004200696187126280849240) else
  if u=10 then (66, 386040909966337043029152530479588765104490035391003296252871566802370876318921149361875270271981568360230420158528541885374334356782874026517982666895780457935889817161093704509400675699613572630180266068696219394660040093673641432072147380328732553233894344958650776499217575791560844477084071222439703697084667168448) else
  (0,0)

def p20 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (81, 282107721161892118587707626249207328623732819013333312372975307916751711455769907567234313828825109459051777294151293411291817122052554006887884262911952819235385603532304526722223587081568845074085920691440274140877752656304681683933836007939487543900252338634524271687299982946547589894715701329749066793234152554266290807561223981330718379137253688113344138976512) else
  if u=1 then (79, 262733705674515728984027615538310105583575791546928123516026587856675897692496547113617565510331127908689841303580128729084145336733324590551876050320137612239031623371068444640399300535803667938845195990068828917712108843203692574272931337927599559665757503497661123075203169453558032318175609236711213010321708480781505617102072202058462692225895989639072) else
  if u=2 then (76, 7467357454517291943190286993039134433116561540337725513434713625092951187804744512955521970472242260289716626973785321225084033462852335078673646927863658619129376860351300421676929241404865085776923865452336464784533747130973741732203620730798942335510935462774886072837079079165792240188303655666098064017843155459939249828875924637505582080) else
  if u=3 then (69, 184001268917534884423894293689888606979148257824350489856378129602824465979407837252222890849286536576699375481203855087734336841931408988330669822634469242765460972874283168965725355067590796382683402943842511285669023608081305522321161780484716067425451284954189447863610681659270322577885836578286729459008567) else
  if u=4 then (70, 6032162918238784021907165604989621095963488696442909252168386297124780828011888264024118987079049593861363523268886642864042934055724714941335278455198895024685228295477010818725494624596358874396694943508367741418567353631413581691927858978196773137314166038579508983559764829690947277541792491046794609637597513632) else
  if u=5 then (70, 6032070409583608172608968696464085972506078993206385017203353792670592000760998782308558866984016660906753304243549644562251384588258080652968849916799745509972970811955078985038929805138818472540012225076166636232667526072992876148583878633798434714102458986325991812470621616499909346083721211149927442945961040982) else
  if u=6 then (68, 5617812185772569801260033793493259228265021665915938766560988232534191599740748304241134068700539981304369078016354571196705750875383992659287141129515620573093733128668430936308017590864738189787135314966840998002977960523437044909051491540253491389353235755891804014132157272231387728294034134327947828580) else
  if u=7 then (68, 5617777242355760536391207656405117927278295760912368460263148058688032989135160935653473197094449373149251289615254233943358383878737484251751031351946367631126135602708307067134244564772717501561137463014640405378293896108051074231118227617547116005622404298044415285365402298145495474429149034401466336435) else
  if u=8 then (67, 171440587635434142526025388972323413110453898823556084066957206901084315219605163230130850418454148686159992427794962432021458221929604744788967915775052123795071089590778043727528526494829737762035961896716914758635715491342903313041949266505329407284365415730295687564605519215071908892945152656409872) else
  if u=9 then (65, 159666991652188004403955847692746889956182628555643654520609261139688712784742658316919526244254744207216468139494479981036186930910803944029474915273086091617203229560608607128448986239482412142531278347257898595975930578300876485822540297372026441065023690321825761321423066885674167066461192) else
  if u=10 then (67, 171438736894804697939974729214129622996088474991643049463814850946397399776293938126649033992030811827005848497324413208037562429710707170033171175446262486268296844833872422530255403492166378776213320767043741717603727452173179890654305323184078665327020239997424725203682675605104111557623189763976024) else
  (0,0)

def p21 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (78, 26527136665236017458911857694611152620381537279913754928599662727265368991222944755204968697421312183221665631049784641553391835554212284496194382029862859916529803076699996153306975197808589288052422129505349084695981203185536691337756510168103305152621592203985247348608320987401217829425185293495323375096056262156009188681920) else
  if u=1 then (77, 1619298463779964311536466903657015049410532466319592117818267888866342796973928380065803196903838197604125055538341736562702322236595248236357689447688416139809990139292854867223616567958931326025441122622630570849155513412180772761290051295363996301568156533116646527818173904452752151873131194935357019554650752958492411648) else
  if u=2 then (74, 368152982261825951126231028823475815722953938071013004673658062192548322007410035907840650586137172493212272436927336729473009191676407798503273880034946801483131216032814276846520280113026339854043679572332202802747953824848248192727383703757372183682586012249093821101097860727800572917980627935857433774055840) else
  if u=3 then (74, 368167850488311107921867974106009805114461516942091384702043178570816275822604504828861595471066613617307666128310745932860825979676286707977832266226426741635703568093750352619109550146330202508409399944754320561194100974089998057661512222610223795583142361787782408002574754471354057625686965186227235383753100) else
  if u=4 then (71, 83710527516725618706269171464208040629583575218112937131254052188357723947270661718954567036487855180537519121028148890230295918532911374470002985512299834923927176486413586865364149956158603031985838777700885228386506110608447488196384580339972076276400914866509572126109830901081702707523294390296) else
  if u=5 then (70, 5109336419515325824960335291276436156120874596600720403077911238646512929566847950121071927992730549783885335571181663729824153613001332121290375734257741598094464732147170546116873358521438652390362973289070464544463996255773898539425923519381777827005821638500151516169747452240186927280190020) else
  if u=6 then (69, 311850064818035739396168309354081362535692958025034891433966106993666986415310398526983835150852456902869010429315473289259879049187429584365196495679191489611348230725025100368636736601436548151429279123857067089342126433134217391847981098147712365901185431851830300842134422439000013378068) else
  if u=7 then (68, 19033811425190373825518757069760087771319145684280001303943465239317843736757368274486770713346229533566703166763433532578795781142859784484858579056577652963566521317411746879890212880757002916978845042827313745946707293077120240220483597703766888588482438267841791845085516461430429552) else
  if u=8 then (67, 1161729843648888756221569719177089796097120604388890603296845836801977586474278711183576489393151692208156615406888985723743382481801935908959233700658250086461583279006932590094955565675641026641618062930203322354817178177351333136011464015730835016953719347399242348916548149390576) else
  if u=9 then (68, 19033748527251378528343966032237189145349517793663637757109011350653871552900517578766732308367261744108977004710090599757037384640186150310273691587670349640458897042453103531835891499629735488467377338735380515559711953088729456000530868224280247416821138568078930273572593700838617892) else
  if u=10 then (68, 19033421345440427459710600333818831515008268692428734019100238953570134903858946552368523775900565076130032816669123957163158456330051061582987698692196410220719132541068615826627844434554940471421600583800993073555292292328674703881726644639183321104620833876987324421033774233699926952) else
  (0,0)

def p22 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (81, 48245635217894265998047161395912793710501226678386175817176228044408887304571633924012466138922825811339816895369320649144280555099651578325175201135286017321345734756833554002502144210569781470844507416129957966367771010304710264159925815398480933606557307998723358466813271361224379161331519893284629811354378679776) else
  if u=1 then (77, 10713758529429759735484442865182919919470769402549622138591533940973357527801010347925108220317017209269423375258830734897039727719514669747614277729086790735287260507684007680542985989279980343491584255436423776193803041181282265138823196626538336336323514388178255166683801966465071422668600238467296) else
  if u=2 then (77, 10715417613541343644191047178627812570778159577208427034753968926871156089454634747119707818492451587280481810526069526805187814984964080388583318249557257132894517351353078913982386457998100313750604192709394189997582042416622738394699640060449806011855441454279408106218983773329587671293676449578656) else
  if u=3 then (70, 4329743527393856302377298077379002944267014262133648335563914663435569528260169840071958879427912194678721631629212781387598661520879696405508169102153852416492982216723133297751494652934490773135401220147321895561463304767859383231106363168030322106446356137497546451651952) else
  if u=4 then (73, 2379225911291244657628011135063947383267347247246575692489803411294419677106922367916422088447289494568174287683529073549572460910323703524169422690963882556182491505173568628499674325618753793055275297356527653280432333671425831091087333630483029215531830239776110630514847322657133896) else
  if u=5 then (72, 290432814684433586681822784174333088857639735301707277759029179991763899859036026631931343690988845228934962663281193116237412404500211156544122829836963471641697766571278998022971360922797608033186793893981982348538325433596164766673892130135310315463031906493372383272477756587924) else
  if u=6 then (70, 4327802663059707330728863155633076565681624144275429608767143778462929560971229766848774894375105761157715647557765189381695810557395529104280071179777654461262772133144018176489917334125925865774933523037851771460934197714916066972544009688837904926243629811004252103287572) else
  if u=7 then (70, 4327792031258123903225984239354469692130145723447538100526220192323508189240575998157116807990478629638478018448626692906601427333084108778387973837680742543188962341295270838803592863019828720662652793514738106891466440006344118212715873806540329479957551799474463233248272) else
  if u=8 then (69, 528305658572938511633334649754204206613905244759731712507448627403386487612428006180139047057781330249979286039843588591750120187365741280092099542188788714112738680513558230042498489769458698841286674525914933981156820976555366625366335629394851683815336356867650833136) else
  if u=9 then (70, 4327806859178778121999295031318385542964721811533844462618357364473772127175984195356437469117315936551061446233182248973684886393488874760975341091170999951830829347792064582533257525844281911661194845021275234732033539748664327775977664828032476161975066136747788131335352) else
  if u=10 then (70, 4327747747323683549442599843166649164757028768582371136840420417931776148195073176114027382892141507120778016848138144059807118227640026105094827944452950594445234702959202250832366218883747643793292608705518586968833692879491279769815094625203645709099056812036119659402496) else
  (0,0)

def p23 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (83, 334868831076845406711114150139094203238355679838465952580835486327495503618085558538053470639546828559608507293535170211146659887792588839165661212017272034188742091347903238961813708827806674626590291217246622372739078233855259598917756504960670092935211339203174794110195772325127004678276350678880) else
  if u=1 then (79, 1189552022446770678874970154466804995662819969618875135777577783369398913460718619524427369700386494785692593177451179598396135560197469223424023234053057271255835354836856564347296527636702306754576516125671628894461430949855594569897018144826388163252507212211628846342548585820780560) else
  if u=2 then (77, 70916648736874040004822990585800895900340889086994779373280537453539839422293572673314791264873103244857123743716827837752027895276000938526599393086446452574025496116248717919109755217461945883058708922148866681857789082565473942389453214062489926600007822495782100534086303360) else
  if u=3 then (74, 1031752976326146866952566220976959690221072978493350304721464573122978732877116286174522945212463147665529383525619671548851173564743731681052081475045572565542197112906104120224947024657223046932394482125861047515039941531789680806559945001103821344020723729073722130) else
  if u=4 then (69, 894922842981224841708328177230688962508031863479772063943756759991505133974678569701924552412971946434179288478762153840597518755728948549638170132159193469387291081902166652447132084972902906370543029257066268159066966108597435452650819460715467560) else
  if u=5 then (72, 61500930635632352364009562880451064963912462318074541948386912031488251976748038185863444440622580744921755407260278687194289914963886203339074290794043281689064350479847295618289848040150953582704302896508176534268350248266185054775789517189771383721986915746) else
  if u=6 then (71, 15015085637132353762443013853523363252486876687885681427286334080601211677354220368046286551557574254490690045624275769407514925729760932319218977650361950445838180578300245109940954717518056618575108799656481557406649410269002988226747867264926986028589360) else
  if u=7 then (70, 3665740607715394384847924219025954949700355802291119034804894354468940951392508184467184756460256197549161279761547285192019516375174618128462069847848050393200854058011532978712605592721762643998890964654934192087742000212567371461649571583624511699780) else
  if u=8 then (72, 61501739181434107757681463681789636390895686995241543474661087192715081959212785885017020820922731543188801931532668786980942175127278229506604074369962905592289307954462805960670190445750395993122139655834657002991499211881427134029037311715175119297053588416) else
  if u=9 then (71, 15014805454421683319719216837486605506938835896613598855960427544188593900155599416153092144571331676281748374303199215678940369456846851729156965586108097676278745900799204262667592090699444295087056873721050227602250373866345988796046430864650491165755440) else
  if u=10 then (73, 251906623807885088805516262320627939479777322666851630766790848024026705856180501911928689146019309511741325158579330902707136778430441724121288743224495979835293222148898494811060189555588048410802173166644307916581467707494762493956428922754101395781502011484664) else
  (0,0)

def p24 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (89, 2554611726715781191469342560811600199272156527783064107418906773323594201633000612192881008185806739806057393000229698233558722410645568050582036940643291864970739200193964166394766519770470261497633603108255279994929151818268625357902438716697376647235313888011869144467922893028752468131977632) else
  if u=1 then (83, 34626419737802568673626848573807447859836807305207862852856719897271623825890883881776090615326166909094145953889350177471278003369978591294920378368774225687447027469486080340925769994240965077589157880601397983935360593617428719746870562987363859758661257570933106459091552) else
  if u=2 then (82, 16905073870216445709771731457317546932149335097787054305129440650086806555548361833198986333020083112027981806986363336437933836467024986581870957008415790681608134865224364686454361429492587729726522708872622830693497294084943347677590159096711568074147128816310400261312) else
  if u=3 then (78, 961219511405540319565323497819834823285328293963504164239871198683998428297946437694549680488473392568558068071444973137766967634757163500009470544885825223886911397272405933740660485482548038918175284540716947624628866116479134185239331682470395341857774147) else
  if u=4 then (76, 229087304565572544902849031232110188887038815841988656616255517061962648403392348264329913099028535072089711154129016970672681350976940684003187214683730621258200676508788133472593591890744637809575374479673428102960998252359268643153096924563212425268) else
  if u=5 then (76, 229131168609636328305122630940501495475072288739090640038924926802140827047373029107278586041590657616482373588726038426721872808724410899338065254705194959287493565959393768992999648435560244358880230782981468952893522760682152667723788044350171292428) else
  if u=6 then (75, 111859947533713505498278912672804311967177983484025488163826764403926451327490093662978729604946115033295806665175787427385052790188482792969532514785927908120105495833184000035125500965013604027304668120503779516481705403690028018975429488060658992) else
  if u=7 then (74, 54648637395430055291317782282444820058632088657757311576179654570442934906895210747650840013563895941150963438321525446565828852080505622327534852246625111709074837850450845800528719936655292015641959536858515251329888703478088496958267934588797) else
  if u=8 then (73, 26656228938547539880106662414117703082825033290749138376212682476968710514174054495270344747877070763795045604140205087706060478187505336551041837303974182563306500225387771754183139869262534962091528401979748630843491596410576046637903956832) else
  if u=9 then (71, 6383985436680449716347793896275204871490868086494633927005169647025998212691554080998070463818378042755830641889485355392075491316022022685416915148147193193732913886462220670976453654325474583408755848378498339543878761188991582526532) else
  if u=10 then (75, 111851740060560688542739243334424688278037435591163007508473599952444135304613889108409461107439727225207644643573964908481902387034955787106420121606312625382266605714631197114261627287135028936433420023115369685123355284699619963229438201357644160) else
  (0,0)

def p25 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (87, 3935924470460390639600749408193331080906439611269659948105586399117326149708675033198115200894874685162579472105137444469504841257606469038434820165191317210078435268657741506486135608142869895044159986663782185947235451158160200517029549657182002880984506056736) else
  if u=1 then (84, 3665957813197360646115188128393658573545947525172375482323247740663606508179902319823515331339341553301471572541570383143813801651364554264846403572032358685859370612837452792693586873380517345820900830462102877517105979636696550081193942845385466991200) else
  if u=2 then (82, 3496001601062027403439001479940731105337891474783492797402560721191208719573871007543831629510040167897470125712314570237764583755453936109056417087797021569650393656933912400507716488728839201898893038986977232025800329283007727892926246544881440) else
  if u=3 then (79, 3255910306401806208570858978866053612859100111441032460918774498004940745622138863951245129536873550824940943352096375441589877397790508436476487488162303895132703983533575791525695600072588364076166406592675575998107209600827647746693146) else
  if u=4 then (75, 2960438816776893384053052505980608819219237588172116808830341058080386485531768019131316558700903144016210811427071140570858081458432087519917805104538209174174096167347681939496523831745737328297216590886021020934650346179516) else
  if u=5 then (76, 3032405493400051697033435517040281040721730034626022184199093215926146787366960700217859216673549713188552482285965099449831332207326760904864477151150822431252736452140812211309534874299878885085298159180300650534816203486144820) else
  if u=6 then (77, 3105016573287560810149376954873357404828376555331066588188702175833715223993576753455999463294454498248722186651305375980617494591635361320220909486559153721912928083085239650220725593318819134099839369177019736036207038908829685928) else
  if u=7 then (73, 2826867511989116937394194505629471776722110261122117393031304000693642497551611241826677140385956839858566989208758958338765083404559031895933436077606077166480480256800797792967290093101354700362228240119368932430279338) else
  if u=8 then (75, 2960508781598014372947973190148283298785249178642069940528363316612447176183430008703915408842903345929136991323973961789784207470180298452446550952833623917489106731333005817651301152605417328975811671094940211135459930768056) else
  if u=9 then (74, 2895047837460451827026530302092551555605308895478455253621425677288187206312704491315229710753514268447058967001824811747647290721743799764200438276982258197789860211499339564649504825141555193128491051523677919650728578040) else
  (0,0)

def p26 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (90, 3413924580700589414002440102951972069527605757150941077808672034891278765246776428420172379904611987905972351264542809365006810997861730630978241657854979025551518918950460654054082964398621818405081919964026863465303027631319719808393448884032) else
  if u=1 then (87, 25441386712969062053785726957559178610830919702236985789579753657183737838886085765356950212134532480937086249310212828005391552775520672120400374082563093085126567576881004258120203052354712660391368748141467601683467326530948467105184) else
  if u=2 then (85, 97029635194856812437440614207355248769322355608114866161393216879057213058735754366452980593492192714934122552466462408177111284892040074906296609646955080774537598433149377020341431460466346385726123407255076814011255557422411616) else
  if u=3 then (82, 723098764980542492217512878519122337314713848724052132910106717283933698109107729911726484752573742636022230172278981634328725782246109037670743088979502557324327967877309153509226819206303230214946922268533235607945193942) else
  if u=4 then (80, 2757160264209044831726005455785914370471788729387992504466947568227647079570654195514962843751010525737292268051939832720330603826910298365197274828227660958492743005584988259099079088635105154887718124743795185938532) else
  if u=5 then (79, 5389929865406317522679331956955514539888532772567691518644723842387789785287294701443675642022326995246703773994472548574522534122213675209052140115080465200921275321804312726963543612565886608119877167469338129884) else
  if u=6 then (79, 5383611853318562570075472763166786738245670703057617271717284509244963264957270877965078132917969654036090884180925652540261554040955375652992438160258981526316885303092102185442468881476176701924549095991296680524) else
  if u=7 then (76, 40315479308222414931303050786190818785042420271266974271020577696247059950527472219976820941565973347894857890362668732646016642780810069360120369085285871378594433554454084304859613108767636155586260917687) else
  if u=8 then (78, 10527569076172199874458909117691960985025545677825822730427592729556638594544220026820378225633303569497784577081123269293132180711832228010282904636255147313197620985157038140764477915601019152249315490126593192) else
  (0,0)

def p27 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (86, 630440021056078812468330583582896269699349520729126184953459658298044311109189081338313793385569358912028894099350924910815924487480825036004524950213792389626158804033904351401574934816852842879121105969280) else
  if u=1 then (86, 643209129243715332757047332523964540893104790321356024021624529754313101151750574705791978199716019592498155648783965291468733492187052183035623066633772738770777608393326589330100770789716759071343332968080) else
  if u=2 then (85, 2507956872542353570978929385935001871773216514025963215980545112721499246683162806947770618530209608657336126969978375030063340624425950086499808074973035098373911613033517768515566180414288278007233425440) else
  if u=3 then (84, 9799152805186605394833015504543876908424385939707847154773246829259482001317455596892158896611333506748309877144479907821802213127170495155318775793724409398205207703577559768898343045162342403594445319) else
  if u=4 then (82, 149467654309837209158462673106928782964545700095549722805889507263231327568522135902631606897125609461281873050026454400938945584050710351757686412340472270535962441525461746098051535601839866168000) else
  if u=5 then (82, 149505682084800815804629891806294052998662562942032297895056263916002923851942297404926765922800429585429768276470150324830772033839156785185764518583073775322846822791367471843544548664298781142710) else
  if u=6 then (80, 2278728507123275844058514388164537332066554505458388682971784040029242142906620678666397591494565194638120318053643183040830569605798141938910583593272434478203809586959383816891263866664916424) else
  if u=7 then (81, 583919408112626018966680175827851521477469197148486639592620445394996410018998318429008770378810962556048100821722184516220983648721588762454598998302343586865518252613827624274503818358005619155) else
  (0,0)

def p28 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (92, 36430647800487419363889777935050109564002322905606192872994071016153434337869692704747541196844342963798671528283927470847704587489321514108511883576820303292937662363547670946677929043022031456) else
  if u=1 then (90, 2234405666761015247940938595944497675518435724079292681796841915126185884871966336379519536052921399235955062815888040579701876835128930447436959372588802774145084962716915081385769520010032) else
  if u=2 then (89, 17403886973779416777768954066092743138121125046014143492403260097650018986233361879774310081934082497713282719028427001149260429550540378670067593800724331459848091463655979867198853492192) else
  if u=3 then (87, 1063338485401347531481746654176884964852315712142673451672163852887836343731569284227566608105092092261864180388559917298990063512999435615194620714530362906575092187748630019338312927) else
  if u=4 then (86, 8292894979808896464096304810103205568280102082937262509588745385289813695191097774828129592243354460025373628595786092985854314376642108103882811893652648925291352158861502806532152) else
  if u=5 then (84, 508359438911803567739715924507210970406549140600392604760452583784480675840573526966453622763483316185844549536020183117968320875891710713191177011541966171299214666307218561756) else
  if u=6 then (85, 64798734950532571142826799332085181637777441767657950679612593353032692666432768485201422239739602589235159887377912530669175340236488534848200625715354213013656003731059305860752) else
  (0,0)

def p29 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (92, 6856581877169047553302968773433086093308571483610700489873344819708019950526376739853754566045557564901813444907126012940707119061605696402322047798459816710235678848) else
  if u=1 then (88, 451091546948651387154221193090711780707825705092128081294605318220778170646938684031577644888788463750065296824569247975777911997817138841159193788869775949248) else
  if u=2 then (89, 28111426130588832712855083392994076185157967261665682212809975093145737500163621222754757220760169149314061389594948589529883958989429885306902373465876806840928) else
  if u=3 then (89, 28118617752985974066980679639995638996156577393208701094971018888468307765336538968894764011039458768568845960555905773934566497590866456016751046825171652306268) else
  if u=4 then (87, 6858644982527003591399688875669429989878955337883923387862404369698078853741557253428828949943975005081114919751695449150332710987142745623301779465111675596) else
  if u=5 then (89, 28129736595523982544213410506924305744223730082175029405703122204886600399637034290590584186743409118731722945269735955797504002173268244178281580847993044960508) else
  (0,0)

def p30 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (93, 47550880122250751851472678407532833954938234111898457179426892231421008693830125451350396903747741949062971611568474393136130030867786797856) else
  if u=1 then (94, 1638279381289895951869098131027953231600357247350228340155874189852972589268894754198455888057910136832593940785827774668913441495469258821632) else
  if u=2 then (94, 1517464760088343446228070960974958068944171543011528075221540885606397692885369925568770552457926868752815336500515188434048233944196375572832) else
  if u=3 then (93, 48329253398642275892074427311538910682649559231750225292456137256649024270295918485650618804834343010283419438409648303797646474387066056481) else
  if u=4 then (93, 47408886737161316563802112745955150392264682074299310040462374196318454083413418650852234983372842245849580780802644477932896975534785168836) else
  (0,0)

def p31 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (100, 1283944484986375887267652517384961730700227280687700555763093264971833559899555864855825330613476675347140862836941723072) else
  if u=1 then (99, 80670526678141862913316358632562261261431877093973326092605147641998229548824482616614422026726960584013777734098752240) else
  if u=2 then (91, 18660567331057136039131624948414767938151816340500067890048154065068399937169791634202945224875016391262156000) else
  if u=3 then (93, 4830348578972552413104877230592034967405374188369598080933751916898571416786881329580516756018086107649737683600) else
  (0,0)

def p32 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (101, 7804577093086596257456306365583365870779604306867540586661573178753000393219638437424848032) else
  if u=1 then (102, 100962355435365177033823147882637600275330691449042837547814284951314723887282767806058758992) else
  if u=2 then (103, 506042502878319035632991798942792564072351599115711179880152158859779409316083126520504341792) else
  (0,0)

def p33 (u : ℕ) : ℕ × ℕ :=
  if u=0 then (100, 145085952423904341220972369487807219932943292663750164973376) else
  if u=1 then (102, 12871800933518245155894354274118521495122515990663391325599520) else
  (0,0)

def P (u : ℕ) : ℕ → ℕ × ℕ :=
  if u=0 then p0 else
  if u=1 then p1 else
  if u=2 then p2 else
  if u=3 then p3 else
  if u=4 then p4 else
  if u=5 then p5 else
  if u=6 then p6 else
  if u=7 then p7 else
  if u=8 then p8 else
  if u=9 then p9 else
  if u=10 then p10 else
  if u=11 then p11 else
  if u=12 then p12 else
  if u=13 then p13 else
  if u=14 then p14 else
  if u=15 then p15 else
  if u=16 then p16 else
  if u=17 then p17 else
  if u=18 then p18 else
  if u=19 then p19 else
  if u=20 then p20 else
  if u=21 then p21 else
  if u=22 then p22 else
  if u=23 then p23 else
  if u=24 then p24 else
  if u=25 then p25 else
  if u=26 then p26 else
  if u=27 then p27 else
  if u=28 then p28 else
  if u=29 then p29 else
  if u=30 then p30 else
  if u=31 then p31 else
  if u=32 then p32 else
  if u=33 then p33 else
  fun _ => (0,0)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass0 : lane 34 17 S T P 0 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass1 : lane 34 17 S T P 1 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass2 : lane 34 17 S T P 2 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass3 : lane 34 17 S T P 3 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass4 : lane 34 17 S T P 4 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass5 : lane 34 17 S T P 5 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass6 : lane 34 17 S T P 6 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass7 : lane 34 17 S T P 7 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass8 : lane 34 17 S T P 8 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass9 : lane 34 17 S T P 9 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass10 : lane 34 17 S T P 10 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass11 : lane 34 17 S T P 11 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass12 : lane 34 17 S T P 12 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass13 : lane 34 17 S T P 13 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass14 : lane 34 17 S T P 14 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass15 : lane 34 17 S T P 15 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass16 : lane 34 17 S T P 16 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass17 : lane 34 17 S T P 17 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass18 : lane 34 17 S T P 18 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass19 : lane 34 17 S T P 19 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass20 : lane 34 17 S T P 20 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass21 : lane 34 17 S T P 21 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass22 : lane 34 17 S T P 22 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass23 : lane 34 17 S T P 23 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass24 : lane 34 17 S T P 24 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass25 : lane 34 17 S T P 25 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass26 : lane 34 17 S T P 26 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass27 : lane 34 17 S T P 27 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass28 : lane 34 17 S T P 28 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass29 : lane 34 17 S T P 29 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass30 : lane 34 17 S T P 30 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass31 : lane 34 17 S T P 31 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass32 : lane 34 17 S T P 32 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass33 : lane 34 17 S T P 33 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem pass34 : lane 34 17 S T P 34 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem passed (y : Fin 35) : lane 34 17 S T P y.val = true := by
  fin_cases y
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
  · exact pass32
  · exact pass33
  · exact pass34

end Joint34

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JointCode

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

/-- Both holes in the middle-cut range of proposed reduction #373864. -/
theorem two_cases : ∀ d k : ℕ, (k=16 ∨ k=17) → k+k ≤ d →
    ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 → purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  intro d k hk _ Ψ ha hn
  rcases hk with rfl|rfl
  · exact middle (k:=16) (S:=Joint32.S) Joint32.T Joint32.P (by decide)
      Ψ ha hn Joint32.passed
  · exact middle (k:=17) (S:=Joint34.S) Joint34.T Joint34.P (by decide)
      Ψ ha hn Joint34.passed


end JointAquila
end
end

#print axioms JointAquila.two_cases
