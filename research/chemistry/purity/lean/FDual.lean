import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

namespace FermionJoint
open Finset
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- A common three-index tensor turns cancellations on permutation
orbits into one inequality for the chosen marginal. Arithmetic is
on signed integers. The packed payload specifies weight rows at
ordered pairs of anchors. -/
theorem dual {n k : ℕ} (hk : k ≤ n) (D : ℕ → ℕ → ℕ → ℝ)
    (normD : D 0 0 0 = 1)
    (d12 : ∀ x y z, D x y z = D y x z) (d23 : ∀ x y z, D x y z = D x z y)
    (rows : ∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), D y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*D y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))

  let bin (q s : ℕ) : ℕ :=
    if q < s then 0 else fac q / (fac s * fac (q-s))

  let total (q : ℕ) (f : ℕ → ℤ) : ℤ :=
    Nat.rec 0 (fun i z => z + f i) q

  let every (q : ℕ) (f : ℕ → Bool) : Bool :=
    Nat.rec true (fun i z => z && f i) q

  let unpack (width bits b : ℕ) : ℤ :=
    (((bits >>> (width*b)) % (1 <<< width) : ℕ) : ℤ) - ((1 <<< (width-1) : ℕ) : ℤ)

  let weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    total (i+1) fun j =>
      ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
        total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)

  let test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
    every (m+1) fun i =>
      if x=y ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ weight m (y-x) i g)

  let Payload : Type := ℕ → ℕ → ℕ × ℕ

  let line (P : Payload) (y x : ℕ) (b : ℕ) : ℤ :=
    if (P y x).1 = 0 then 0 else unpack (P y x).1 (P y x).2 b

  let entry (n : ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
    if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then line P y x b else 0

  let charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ :=
    if n ≤ y+y then T y else 0

  let origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
    (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))

  let baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
    (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)

  let excess (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
    entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)

  let orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
    G x y z + G y x z + G y z x + G z y x + G z x y + G x z y

  let lane (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (y : ℕ) : Bool :=
    (every (min y (n-y)+1) fun x => test (n-y) y x (line P y x) (charge n T y)) &&
    (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))
  (∃ S : ℕ, ∃ T : ℕ → ℕ, ∃ P : Payload, 0 < S ∧
    ∀ y : Fin (n+1), lane n k S T P y.val=true) →
    D k 0 0 ≤ (n.choose k:ℝ) := by
  intro fac bin total every unpack weight test Payload line entry charge origin baseline excess orbit lane
  have dP (x : ℕ) : D 0 0 x = D x 0 0 := by
    rw [d23 0 0 x,d12 0 x 0]
  have fac_eq (n : ℕ) : fac n=n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change fac n * (n+1) = _
      rw [ih,Nat.factorial_succ,Nat.mul_comm]

  have bin_eq (n j : ℕ) : bin n j=n.choose j := by
    unfold bin
    split
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    rw [fac_eq,fac_eq,fac_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

  have total_eq (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i ∈ range n,f i := by
    induction n with
    | zero => simp [total]
    | succ n ih => 
      change total n f + f n = _
      rw [ih,sum_range_succ]

  have every_ok {m : ℕ} {f : ℕ → Bool} (h : every m f=true) (i : ℕ) (hi : i < m) :
      f i=true := by
    induction m with
    | zero => omega
    | succ m ih =>
      change (every m f && f m)=true at h
      rw [Bool.and_eq_true] at h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|g
      · exact ih h.1 g
      · exact g.symm ▸ h.2

  have move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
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

  /- Compute all coefficients with two short one-dimensional sums. -/
  have weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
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

  have local_bound {m y : ℕ} (he : m+y=n) (x : Fin (m+1)) (hx : x.val ≤ y)
      (g : ℕ → ℤ) (T : ℕ) (ok : test m y x.val g T=true) :
      (if x.val=m then (T:ℝ) * (2*D y 0 0 - ((m+y).choose y:ℝ)) else 0) ≤
        ∑ b ∈ range (m+1),(g b:ℝ)*D y x.val b := by
    obtain ⟨u,hu,hw,hlast,hpar⟩ := rows m y he x hx
    let W (i : Fin (m+1)) : ℤ := weight m (y-x.val) i.val g
    let Q (i : Fin (m+1)) : ℝ := if x.val=m ∧ i=Fin.last m then T else 0
    have h1 (i : Fin (m+1)) : u i * Q i ≤ u i * (W i:ℝ) := by
      by_cases e : x.val=y ∧ i.val%2 ≠ x.val%2
      · rw [hpar i e]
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
    · rw [← Fin.sum_univ_eq_sum_range (fun b => (g b:ℝ)*D y x.val b)]
      simp_rw [hw,W,weight_eq,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i _
      ring

  let Mass (F : ℕ → ℕ → ℕ → ℤ) : ℝ :=
    ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ b ∈ range (n+1),
      (F x y b:ℝ)*D x y b

  let Reward (T : ℕ → ℕ) : ℝ :=
    ∑ y ∈ range (n+1), (charge n T y:ℝ)*(2*D y 0 0 - (n.choose y:ℝ))

  have one_line {x y S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (hy : y ≤ n) (h : lane n k S T P y=true) :
      (if x=n-y then (charge n T y:ℝ)*(2*D y 0 0 - (n.choose y:ℝ)) else 0) ≤
        ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D x y b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hy
    rw [Nat.add_sub_cancel]
    by_cases v : x ≤ y ∧ x ≤ m
    · have ok : test m y x (line P y x) (charge (m+y) T y)=true := by
        unfold lane at h
        rw [Nat.add_sub_cancel,Bool.and_eq_true] at h
        exact every_ok (m:=min y m+1) (f:=fun c=>test m y c (line P y c) (charge (m+y) T y)) h.1 x (by omega)
      have hl := local_bound (m:=m) (y:=y) rfl (⟨x,by omega⟩ : Fin (m+1)) v.1 (line P y x)
        (charge (m+y) T y) ok
      refine hl.trans_eq ?_
      calc
        _ = ∑ b ∈ range (m+1),(entry (m+y) P x y b:ℝ)*D x y b := by
          apply sum_congr rfl
          intro b hb
          have := mem_range.mp hb
          unfold entry
          rw [if_pos (by omega : x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y),d12 y x b]
        _ = _ := by
          apply sum_subset (range_mono (by omega))
          intro b _ hb
          simp only [mem_range] at hb
          unfold entry
          rw [if_neg (by omega : ¬ (x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y))]
          simp
    · have he (b : ℕ) : entry (m+y) P x y b=0 := by
        exact if_neg (by omega)
      simp only [he,Int.cast_zero,zero_mul,sum_const_zero]
      split
      · unfold charge
        rw [if_neg (by omega)]
        simp
      exact le_rfl

  have mass_lower {S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (h : ∀ y : Fin (n+1), lane n k S T P y.val=true) :
      Reward T ≤ Mass (entry n P) := by
    unfold Mass Reward
    rw [sum_comm (f:=fun x y => ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D x y b)]
    apply sum_le_sum
    intro y hy
    have hy' := mem_range.mp hy
    have hl := sum_le_sum (s:=range (n+1)) (fun x _ =>
      one_line (x:=x) T P (Nat.le_of_lt_succ hy') (h ⟨y,hy'⟩))
    have mem : n-y ∈ range (n+1) := mem_range.mpr (by omega)
    simpa only [sum_ite_eq',mem,if_true] using hl



  let s12 (G : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ := fun x y b => G y x b
  let s23 (G : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ := fun x y b => G x b y

  have mass_add (F G : ℕ → ℕ → ℕ → ℤ) :
      Mass (F+G) = Mass F+Mass G := by
    simp only [Mass,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

  have mass12 (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (s12 G)=Mass G := by
    unfold Mass
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro b _
    rw [d12 y x b]

  have mass23 (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (s23 G)=Mass G := by
    unfold Mass
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro b _
    rw [d23 x b y]

  have mass_orbit (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (orbit G)=6*Mass G := by
    change Mass (G+s12 G+s12 (s23 G)+s12 (s23 (s12 G))+s23 (s12 G)+s23 G) = _
    simp only [mass_add,mass12,mass23]
    ring

  have orbit_sorted {x y z S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (h : ∀ t : Fin (n+1), lane n k S T P t.val=true)
      (hxy : x ≤ y) (hyz : y ≤ z) (hzn : y+z ≤ n) :
      orbit (excess n k S T P) x y z = 0 := by
    have ok := h ⟨z,by omega⟩
    unfold lane at ok
    rw [Bool.and_eq_true] at ok
    have h1 := every_ok (m:=min z (n-z)+1) (f:=fun b=>every (b+1) fun a=>
      decide (orbit (excess n k S T P) a b z=0)) ok.2 y (by omega)
    exact of_decide_eq_true (every_ok (m:=y+1) (f:=fun a=>decide (orbit (excess n k S T P) a y z=0)) h1 x (by omega))

  have orbit_valid {x y z S : ℕ} (T : ℕ → ℕ) (P : Payload)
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

  have mass_excess {S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (h : ∀ t : Fin (n+1), lane n k S T P t.val=true) :
      Mass (excess n k S T P)=0 := by
    have hz : Mass (orbit (excess n k S T P)) = 0 := by
      unfold Mass
      apply sum_eq_zero
      intro x _
      apply sum_eq_zero
      intro y _
      apply sum_eq_zero
      intro z _
      by_cases hv : x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n
      · rw [orbit_valid T P h hv.1 hv.2.2 (by omega),Int.cast_zero,zero_mul]
      have he {r s t : ℕ} (hr : r ≤ n) (hs : s ≤ n) (ht : t ≤ n)
          (hc : ¬ (r+s ≤ n ∧ r+t ≤ n ∧ s+t ≤ n)) : excess n k S T P r s t=0 := by
        unfold excess entry
        rw [if_neg (by omega : ¬ (r ≤ s ∧ r+s ≤ n ∧ s+t ≤ n)),
          if_neg (by omega : ¬ (r=0 ∧ s=0)),sub_zero]
      have ex := mem_range.mp ‹x ∈ range (n+1)›
      have ey := mem_range.mp ‹y ∈ range (n+1)›
      have ez := mem_range.mp ‹z ∈ range (n+1)›
      have hz0 : orbit (excess n k S T P) x y z=0 := by
        unfold orbit
        rw [he (r:=x) (s:=y) (t:=z) (by omega) (by omega) (by omega) hv,
          he (r:=y) (s:=x) (t:=z) (by omega) (by omega) (by omega) (by omega),
          he (r:=y) (s:=z) (t:=x) (by omega) (by omega) (by omega) (by omega),
          he (r:=z) (s:=y) (t:=x) (by omega) (by omega) (by omega) (by omega),
          he (r:=z) (s:=x) (t:=y) (by omega) (by omega) (by omega) (by omega),
          he (r:=x) (s:=z) (t:=y) (by omega) (by omega) (by omega) (by omega)]
        norm_num
      rw [hz0,Int.cast_zero,zero_mul]
    rw [mass_orbit] at hz
    linarith only [hz]

  let Principal (n k S : ℕ) (T : ℕ → ℕ) (x y b : ℕ) : ℤ :=
    if x=0 ∧ y=0 then baseline n k S T b else 0

  have mass_principal (k S : ℕ) (T : ℕ → ℕ) (hk : k ≤ n)
      :
      Mass (Principal n k S T) =
        Reward T + (S:ℝ) * ((n.choose k:ℝ) - D k 0 0) := by
    have z : 0 ∈ range (n+1) := by simp
    have mk : k ∈ range (n+1) := mem_range.mpr (by omega)
    have hs : Mass (Principal n k S T) =
        ∑ b ∈ range (n+1), (baseline n k S T b:ℝ)*D 0 0 b := by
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
      sum_sub_distrib,sum_ite_eq',z,mk,if_true,normD,mul_one,dP]
    simp only [origin,total_eq,bin_eq,Int.cast_sub,Int.cast_mul,Int.cast_sum,Int.cast_natCast,
      Reward,mul_sub,sum_sub_distrib,← mul_assoc]
    have aux (y : ℕ) : (2:ℝ) * (charge n T y:ℝ) = (charge n T y:ℝ) * 2 := mul_comm _ _
    simp_rw [aux]
    ring
  rintro ⟨S,T,P,hS,h⟩
  have hp := mass_excess T P h
  have hl := mass_lower T P h
  have hu : entry n P = excess n k S T P + Principal n k S T := by
    funext x y b
    simp [excess,Principal]
  rw [hu,mass_add,hp,zero_add,mass_principal k S T hk] at hl
  have hpos : 0 < (S:ℝ) := by exact_mod_cast hS
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hl]

end FermionJoint
#print axioms FermionJoint.dual
