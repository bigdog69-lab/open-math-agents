import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

/-! A finite fourth-moment proof passing a middle-cut bound at 2k
particles to the smaller middle cut at 2k+1 particles.

@bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
Uses the one-particle theorem and rectangular Gram identity of the
merged parent by @mrjohnson27. Licensed under Apache 2.0. -/

open OMA.S_fermionic_k_body_purity_slater_maximal
open BigOperators
noncomputable section
namespace MiddleTransfer

section

/-- The phase of a coordinate and a cyclic permutation of its four values. -/
abbrev Seed := Bool × Bool
def phase : Seed → ℂ
 | (false,false) => 1
 | (true,false) => Complex.I
 | (true,true) => -1
 | (false,true) => -Complex.I

def turn : Seed ≃ Seed where
 toFun z := (!z.2,z.1)
 invFun z := (z.2,!z.1)
 left_inv z := by rcases z with ⟨a,b⟩; cases a <;> cases b <;> rfl
 right_inv z := by rcases z with ⟨a,b⟩; cases a <;> cases b <;> rfl

lemma phase_turn (z : Seed) : phase (turn z)=Complex.I*phase z := by
 rcases z with ⟨a,b⟩
 cases a <;> cases b <;> simp [turn,phase,Complex.I_mul_I]

lemma phase_unit (z : Seed) : phase z * star (phase z)=1 := by
 rcases z with ⟨a,b⟩
 cases a <;> cases b <;> simp [phase,Complex.I_mul_I]

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Roll (D : Type) := D → Seed

def twist (a : D) : Roll D ≃ Roll D :=
 Equiv.piCongrRight (fun i : D => if i=a then turn else Equiv.refl Seed)

omit [Fintype D] in
lemma at_twist (a : D) (z : Roll D) :
 phase (twist a z a) = Complex.I*phase (z a) := by
 simp [twist,phase_turn]

omit [Fintype D] in
lemma away_twist (a b : D) (z : Roll D) (h : b ≠ a) :
 phase (twist a z b)=phase (z b) := by
 simp [twist,h]

lemma sum_vanish (a : D) (f : Roll D → ℂ) (s : ℂ) (hs : s ≠ 1)
    (hf : ∀ z, f (twist a z)=s*f z) : ∑ z, f z=0 := by
 have hh := Equiv.sum_comp (twist a) f
 simp_rw [hf] at hh
 rw [← Finset.mul_sum] at hh
 exact (mul_eq_zero.mp (show (s-1)*(∑ z,f z)=0 by rw [sub_mul,one_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr hs)

def weight (z : Roll D) (a b : D) := phase (z a)*star (phase (z b))

omit [Fintype D] [DecidableEq D] in
lemma diagonal (z : Roll D) (a : D) : weight z a a=1 := phase_unit _

lemma vanish₂ {a b : D} (h : a ≠ b) : ∑ z : Roll D, weight z a b=0 := by
 apply sum_vanish a _ Complex.I (by intro e; have t := congrArg Complex.re e; simp at t)
 intro z
 unfold weight
 rw [at_twist,away_twist a b z h.symm,mul_assoc]

lemma vanish₄ {a b c d : D} (hb : a ≠ b) (hc : a ≠ c) :
    ∑ z : Roll D, weight z a b * weight z d c = 0 := by
 by_cases hd : d=a
 · subst d
   apply sum_vanish a _ (-1) (by norm_num)
   intro z
   unfold weight
   rw [at_twist,away_twist a b z hb.symm,away_twist a c z hc.symm]
   calc
     _ = (Complex.I*Complex.I)*(phase (z a)*star (phase (z b))*(phase (z a)*star (phase (z c)))) := by ring
     _ = _ := by rw [Complex.I_mul_I]
 · apply sum_vanish a _ Complex.I (by intro e; have t := congrArg Complex.re e; simp at t)
   intro z
   unfold weight
   rw [at_twist,away_twist a b z hb.symm,away_twist a c z hc.symm,away_twist a d z hd]
   ring

abbrev Space (D : Type) := Roll D ⊕ D

def sample : Space D → D → ℂ
 | .inl z, i => phase (z i)
 | .inr j, i => if i=j then 1 else 0

def mass : Space D → ℝ
 | .inl _ => (Fintype.card (Roll D) : ℝ)⁻¹
 | .inr _ => 1

lemma mass_nonneg (w : Space D) : 0 ≤ mass w := by
 cases w <;> simp [mass]

def factor (w : Space D) (i j : D) := sample w i * star (sample w j)

/-- Finite fourth moments. A basis term restores the second pairing on
the full diagonal, missing from the fourth moment of a unit phase. -/
theorem wick (a b c d : D) :
    ∑ w : Space D, (mass w:ℂ) * (factor w a b * star (factor w c d)) =
    (if a=b ∧ c=d then 1 else 0) + (if a=c ∧ b=d then 1 else 0) := by
 have main : ∑ z : Roll D, weight z a b * weight z d c =
     if (a=b ∧ c=d) ∨ (a=c ∧ b=d) then (Fintype.card (Roll D):ℂ) else 0 := by
   by_cases hab : a=b
   · subst b
     by_cases hcd : c=d
     · subst d; simp [diagonal]
     · simp only [diagonal,one_mul,vanish₂ (Ne.symm hcd)]
       rw [if_neg]; grind
   · by_cases hac : a=c
     · subst c
       have red (z : Roll D) : weight z a b * weight z d a = weight z d b := by
         unfold weight
         calc
          _ = phase (z a)*star (phase (z a))*(phase (z d)*star (phase (z b))) := by ring
          _ = _ := by rw [phase_unit,one_mul]
       simp_rw [red]
       by_cases hbd : b=d
       · subst d; simp [diagonal]
       · simp [vanish₂ (Ne.symm hbd),hbd,hab]
     · simp [vanish₄ hab hac,hab,hac]
 have basis : ∑ i : D, (mass (Sum.inr i):ℂ) *
     (factor (Sum.inr i) a b * star (factor (Sum.inr i) c d)) =
     if b=a ∧ c=a ∧ d=a then 1 else 0 := by
   rw [Fintype.sum_eq_single a]
   · by_cases hb : b=a <;> by_cases hc : c=a <;> by_cases hd : d=a <;>
       simp [mass,factor,sample,hb,hc,hd]
   · intro i hi; simp [factor,sample,Ne.symm hi]
 rw [Fintype.sum_sum_type,basis]
 have cut (z : Roll D) :
     (mass (Sum.inl z):ℂ) * (factor (Sum.inl z) a b * star (factor (Sum.inl z) c d)) =
     (Fintype.card (Roll D):ℂ)⁻¹*(weight z a b * weight z d c) := by
   simp [factor,mass,sample,weight,star_mul]
 simp_rw [cut]
 rw [← Finset.mul_sum, main]
 by_cases p : a=b ∧ c=d
 · by_cases q : a=c ∧ b=d
   · obtain ⟨rfl,rfl⟩ := p
     obtain ⟨rfl,_⟩ := q
     simp
   · rw [if_pos (Or.inl p),if_pos p,if_neg q,if_neg (show ¬ (b=a ∧ c=a ∧ d=a) by grind)]
     simp
 · by_cases q : a=c ∧ b=d
   · rw [if_pos (Or.inr q),if_neg p,if_pos q,if_neg (show ¬ (b=a ∧ c=a ∧ d=a) by grind)]
     simp
   · rw [if_neg (not_or.mpr ⟨p,q⟩),if_neg p,if_neg q,if_neg (show ¬ (b=a ∧ c=a ∧ d=a) by grind)]
     simp


def evalForm (T : D → D → ℂ) (w : Space D) : ℂ :=
 ∑ i, ∑ j, factor w i j * T i j

/-- A quadratic form in the phases. Its second moment has exactly two terms. -/
theorem bilinear (T : D → D → ℂ) :
    ∑ w : Space D, mass w * ‖evalForm T w‖^2 =
      ‖∑ i,T i i‖^2 + ∑ i,∑ j, ‖T i j‖^2 := by
 have norm (z : ℂ) : ((‖z‖^2 : ℝ):ℂ)=z*star z := FermionComplement.normSq_complex z
 apply Complex.ofReal_injective
 simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,norm]
 let F := fun (w : Space D) (i j k l : D) =>
    ((mass w:ℂ)*(factor w i j * star (factor w k l))) * (T i j * star (T k l))
 have h (w : Space D) : (mass w:ℂ) * (evalForm T w * star (evalForm T w)) =
     ∑ i,∑ j,∑ k,∑ l, F w i j k l := by
   unfold evalForm
   simp only [star_sum,star_mul,Finset.sum_mul]
   simp only [Finset.mul_sum]
   apply Finset.sum_congr rfl; intro i _
   apply Finset.sum_congr rfl; intro j _
   apply Finset.sum_congr rfl; intro k _
   apply Finset.sum_congr rfl; intro l _
   unfold F; ring
 have inner (i j k l : D) : ∑ w, F w i j k l =
      ((if i=j ∧ k=l then 1 else 0:ℂ)+(if i=k ∧ j=l then 1 else 0:ℂ))*
        (T i j*star (T k l)) := by
   unfold F
   rw [← Finset.sum_mul,wick]
 simp_rw [h]
 calc
   _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ w, F w i j k l := by
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl; intro i _
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl; intro j _
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl; intro k _
       rw [Finset.sum_comm]
   _ = _ := by
       simp_rw [inner,add_mul,Finset.sum_add_distrib]
       simp [ite_and,ite_mul,star_sum,Finset.sum_mul,Finset.mul_sum]
       rw [Finset.sum_comm]

section
variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y]

def mix (A : D → X → ℂ) (w : Space D) (x : X) := ∑ i, sample w i * A i x

lemma mix_prod (A B : D → X → ℂ) (w : Space D) :
    ∑ x, mix A w x * star (mix B w x) =
     evalForm (fun i j => ∑ x, A i x*star (B j x)) w := by
 unfold mix evalForm factor
 simp only [star_sum,star_mul,Finset.sum_mul]
 simp only [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i _
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro j _
 apply Finset.sum_congr rfl;intro x _
 ring

/-- Sum of squared masses of the contracted states, including all off-diagonal pairings. -/
theorem mix_norm (A : D → X → ℂ) :
   ∑ w, mass w * (∑ x, ‖mix A w x‖^2)^2 =
     (∑ i,∑ x, ‖A i x‖^2)^2 + ∑ i,∑ j,‖∑ x, A i x * star (A j x)‖^2 := by
 have h (f : X → ℂ) : ∑ x, f x * star (f x) = ((∑ x, ‖f x‖^2 : ℝ):ℂ) := by
   simp only [Complex.ofReal_sum,FermionComplement.normSq_complex]
 have b := bilinear (fun i j => ∑ x, A i x * star (A j x))
 have hs (w : Space D) : evalForm (fun i j => ∑ x, A i x * star (A j x)) w =
        ((∑ x, ‖mix A w x‖^2:ℝ):ℂ) := by rw [← mix_prod A A w,h]
 have hd : ∑ i,∑ x, A i x * star (A i x) = ((∑ i,∑ x, ‖A i x‖^2:ℝ):ℂ) := by
   simp only [Complex.ofReal_sum,FermionComplement.normSq_complex]
 simp only [hs,hd,Complex.norm_real,Real.norm_eq_abs,sq_abs] at b
 exact b

theorem mix_gram (A : D → X → Y → ℂ) :
   ∑ w : Space D, mass w *
     (∑ x,∑ u, ‖∑ y, mix (fun i => A i x) w y * star (mix (fun i => A i u) w y)‖^2) =
   (∑ x,∑ u, ‖∑ i,∑ y, A i x y * star (A i u y)‖^2) +
   (∑ y,∑ v, ‖∑ i,∑ x, A i x y * star (A i x v)‖^2) := by
 let M := fun (ix : D × X) (y : Y) => A ix.1 ix.2 y
 have flip : (∑ x,∑ u,∑ i,∑ j, ‖∑ y, A i x y * star (A j u y)‖^2)
          = (∑ y,∑ v, ‖∑ i,∑ x, A i x y * star (A i x v)‖^2) := by
   have h : (∑ p,∑ q, ‖∑ y, M p y * star (M q y)‖^2) =
           (∑ y,∑ v, ‖∑ p, M p y * star (M p v)‖^2) :=
      FermionComplement.gram_purity_symm M
   simp only [Fintype.sum_prod_type,M] at h
   rw [← h]
   calc
    _ = ∑ x,∑ i,∑ u,∑ j, ‖∑ y, A i x y*star (A j u y)‖^2 := by
      apply Finset.sum_congr rfl;intro x _;rw [Finset.sum_comm]
    _ = ∑ i,∑ x,∑ u,∑ j, ‖∑ y, A i x y*star (A j u y)‖^2 := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro x _
      rw [Finset.sum_comm]
 rw [← flip]
 simp_rw [Finset.mul_sum,mix_prod]
 rw [Finset.sum_comm]
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro x _
 rw [Finset.sum_comm,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro u _
 exact bilinear (fun i j => ∑ y, A i x y * star (A j u y))
end
end

abbrev Word (m d : ℕ) := Fin m → Fin d
section
variable {N k d : ℕ}

/-- Exchange whole blocks by relabelling the slots. -/
def exchange (s t : ℕ) : Fin (s+t) ≃ Fin (t+s) :=
  (finSumFinEquiv (m:=s) (n:=t)).symm.trans
    ((Equiv.sumComm (Fin s) (Fin t)).trans (finSumFinEquiv (m:=t) (n:=s)))

lemma exchange_apply {s t : ℕ} (i : Word s d) (x : Word t d) :
    (Fin.append x i) ∘ exchange s t = Fin.append i x := by
  funext j
  refine Fin.addCases (fun n => ?_) (fun n => ?_) j <;>
   simp [exchange,Function.comp_apply,Fin.append_left,Fin.append_right]

def contract (ψ : Word (N+1) d → ℂ) (i : Word 1 d) (a : Word N d) : ℂ :=
  ψ (Fin.append a i)

lemma contract_mass (ψ : Word (N+1) d → ℂ) :
    (∑ i,∑ a, ‖contract ψ i a‖^2)=(∑ f, ‖ψ f‖^2) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) N 1) (fun f => ‖ψ f‖^2)]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

lemma contract_alt (ψ : Word (N+1) d → ℂ) (ha : Antisymmetric ψ) (i : Word 1 d) :
    Antisymmetric (contract ψ i) := by
  intro σ f
  let τ : Equiv.Perm (Fin (N+1)) := finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl (Fin 1)))
  have sign : Equiv.Perm.sign τ=Equiv.Perm.sign σ := by
    simp [τ,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]
  have eq : Fin.append (f ∘ σ) i = Fin.append f i ∘ τ := by
    funext x
    refine Fin.addCases (fun n => ?_) (fun n => ?_) x <;>
     simp [τ, Equiv.permCongr_apply, Equiv.sumCongr_apply,Function.comp_apply,Fin.append_left,Fin.append_right]
  unfold contract
  rw [eq,ha,sign]

lemma pauli (ψ : Word (N+1) d → ℂ) (ha : Antisymmetric ψ) (hn : ∑ f, ‖ψ f‖^2=1) :
   (∑ i,∑ j,‖∑ b, contract ψ i b * star (contract ψ j b)‖^2) ≤
      1/((N+1:ℕ):ℝ) := by
  let e := exchange N 1
  let φ : Word (1+N) d → ℂ := fun f => ψ (f ∘ e)
  have al : Antisymmetric φ := by
    intro σ f
    let τ := (e.trans σ).trans e.symm
    have he : (f ∘ σ) ∘ e=(f ∘ e) ∘ τ := by
      funext x; simp [τ,Function.comp_apply]
    have s : Equiv.Perm.sign τ=Equiv.Perm.sign σ :=
      Equiv.Perm.sign_trans_trans_symm σ e
    unfold φ
    rw [he,ha,s]
  have reduce (i : Word 1 d) (x : Word N d) :
      φ (Fin.append i x)=contract ψ i x := by
    unfold φ e contract
    rw [exchange_apply]
  have no : ∑ f, ‖φ f‖^2=1 := by
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) 1 N) (fun f => ‖φ f‖^2),Fintype.sum_prod_type]
    change ∑ i,∑ x, ‖φ (Fin.append i x)‖^2=1
    simp_rw [reduce]
    exact (contract_mass ψ).trans hn
  have h := FermionPauli.purity_one φ al no
  unfold purity rdm at h
  simp only [reduce,Nat.choose_one_right,show 1+N=N+1 by omega] at h
  exact h

lemma homogeneous (C : ℝ) (hC : 0<C)
    (bal : ∀ A : Word (k+k) d → ℂ, Antisymmetric A →
      ∑ x, ‖A x‖^2=1 → purity A ≤ 1/C)
    (v : Word (k+k) d → ℂ) (ha : Antisymmetric v) :
    C * purity v ≤ (∑ x, ‖v x‖^2)^2 := by
  let t := ∑ x, ‖v x‖^2
  have ht : 0 ≤ t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases ht.eq_or_lt with hz|hp
  · have h0 (x : Word (k+k) d) : v x=0 := by
      have hh : ‖v x‖^2 ≤ t := Finset.single_le_sum (f:=fun y => ‖v y‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v x‖])
    simp [purity,rdm,h0]
  let s := (Real.sqrt t)⁻¹
  let A := fun x => (s:ℂ) * v x
  have alt : Antisymmetric A := by
    intro σ x
    unfold A
    rw [ha];ring
  have sq : s^2=t⁻¹ := by simp [s,inv_pow,Real.sq_sqrt ht]
  have hnorm : ∑ x, ‖A x‖^2=1 := by
    simp only [A,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,← Finset.mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  have G (x y : Word k d) : rdm A x y=(s:ℂ)^2 * rdm v x y := by
    unfold rdm A
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    simp [star_mul]
    ring
  have eq : purity A = (t^2)⁻¹ * purity v := by
    unfold purity
    simp only [G,norm_mul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,
      inv_pow,Finset.mul_sum]
  have h := (le_div_iff₀ hC).mp (bal A alt hnorm)
  rw [eq,mul_assoc,inv_mul_le_iff₀ (sq_pos_of_pos hp),mul_one,mul_comm] at h
  simpa only [mul_comm] using h

end

section
variable {k d : ℕ}

def branch (ψ : Word (k+(k+1)) d → ℂ) (i : Word 1 d) (x y : Word k d) : ℂ :=
  contract (N:=k+k) ψ i (Fin.append x y)

lemma reassoc (ψ : Word (k+(k+1)) d → ℂ) (i : Word 1 d) (x y : Word k d) :
    branch ψ i x y = ψ (Fin.append x (Fin.append y i)) := by
 unfold branch contract
 rw [Fin.append_assoc]
 rfl

lemma row_part (ψ : Word (k+(k+1)) d → ℂ) (x u : Word k d) :
    ∑ i,∑ y, branch ψ i x y * star (branch ψ i u y) = rdm ψ x u := by
 unfold rdm
 rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) k 1) (fun f =>
        ψ (Fin.append x f) * star (ψ (Fin.append u f))), Fintype.sum_prod_type, Finset.sum_comm]
 simp_rw [reassoc]
 rfl

lemma col_part (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) (y v : Word k d) :
    ∑ i,∑ x, branch ψ i x y * star (branch ψ i x v) = rdm ψ y v := by
 rw [← row_part]
 apply Finset.sum_congr rfl; intro i _
 apply Finset.sum_congr rfl; intro x _
 have flip (u z : Word k d) :
    branch ψ i z u = ((Equiv.Perm.sign (exchange k k):ℤ):ℂ) * branch ψ i u z := by
   have t := contract_alt (N:=k+k) ψ ha i (exchange k k) (Fin.append u z)
   rw [exchange_apply] at t
   exact t
 rw [flip y x,flip v x]
 rcases Int.units_eq_one_or (Equiv.Perm.sign (exchange k k)) with e | e <;> simp [e]

def outcome (ψ : Word (k+(k+1)) d → ℂ) (w : Space (Word 1 d)) : Word (k+k) d → ℂ :=
  mix (contract (N:=k+k) ψ) w

lemma outcome_alt (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) (w : Space (Word 1 d)) :
    Antisymmetric (outcome ψ w) := by
 intro σ f
 unfold outcome mix
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl; intro i _
 rw [contract_alt (N:=k+k) ψ ha i σ f]
 ring

lemma outcome_purity (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) :
    ∑ w, mass w * purity (outcome ψ w) = 2*purity ψ := by
 have h := mix_gram (branch ψ)
 simp only [col_part ψ ha,row_part] at h
 rw [two_mul]
 exact h

lemma outcome_mass (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) (hn : ∑ f, ‖ψ f‖^2=1) :
   ∑ w,mass w * (∑ x, ‖outcome ψ w x‖^2)^2 ≤ 1+1/((k+k+1:ℕ):ℝ) := by
 unfold outcome
 have s := (contract_mass (N:=k+k) ψ).trans hn
 rw [mix_norm,s,one_pow]
 exact add_le_add_right (pauli (N:=k+k) ψ ha hn) 1

/-- No cutoff on k. The statement uses the even middle cut only in the same dimension. -/
theorem to_odd (bal : ∀ A : Word (k+k) d → ℂ, Antisymmetric A →
        ∑ x, ‖A x‖^2=1 → purity A ≤ 1/((k+k).choose k:ℝ))
    (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) (hn : ∑ f, ‖ψ f‖^2=1) :
    purity ψ ≤ 1/((k+(k+1)).choose k:ℝ) := by
 let C := ((k+k).choose k:ℝ)
 let D := ((k+(k+1)).choose k:ℝ)
 have cpos : 0<C := by unfold C; exact_mod_cast Nat.choose_pos (by omega : k≤k+k)
 have dpos : 0<D := by unfold D; exact_mod_cast Nat.choose_pos (by omega : k≤k+(k+1))
 have h : C * (2*purity ψ) ≤ 1+1/((k+k+1:ℕ):ℝ) := by
   rw [← outcome_purity ψ ha,Finset.mul_sum]
   refine le_trans ?_ (outcome_mass ψ ha hn)
   apply Finset.sum_le_sum;intro w _
   rw [mul_left_comm]
   exact mul_le_mul_of_nonneg_left
     (homogeneous C cpos bal (outcome ψ w) (outcome_alt ψ ha w)) (mass_nonneg w)
 have hc : C*((k+k+1:ℕ):ℝ) = D*((k+1:ℕ):ℝ) := by
   have e := Nat.choose_mul_succ_eq (k+k) k
   rw [show k+k+1-k=k+1 by omega] at e
   unfold C D; exact_mod_cast e
 have hnpos : 0 < ((k+k+1:ℕ):ℝ) := by positivity
 have hm := (mul_le_mul_of_nonneg_right h hnpos.le)
 rw [add_mul,one_mul,div_mul_cancel₀ _ hnpos.ne'] at hm
 rw [mul_assoc, mul_comm (2*purity ψ), ← mul_assoc, hc] at hm
 apply (le_div_iff₀ dpos).mpr
 apply le_of_mul_le_mul_right _ (by positivity : 0<2*((k+1:ℕ):ℝ))
 push_cast at hm ⊢
 linarith only [hm]
end

end MiddleTransfer
end
