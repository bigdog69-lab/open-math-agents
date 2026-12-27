import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R2

-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4acd9e4e820db66b0a4f7b2bc9e490d81efe3fd2/reductions/truncated-octahedron-clusters-most-contacts.R2.lean
-- Credit: @drdedge for the parent interface and the paired layer score.

/-!
# Turning the triangular layer comparison into a scalar inequality

Write p for the number of sites in the charged layer, q for the next
layer, t for the internal plus interlayer contact count, and m for
the least natural number with 12 p ≤ m² + 3.

The first three steps supply gluing, an exact lattice optimum test
and a bound from the angles of edges with a common center. The last
step involves only the real configuration and integer arithmetic.
We can assume a maximum at its sizes and a strict improvement over
every split. The first test already settles p−2 ≤ q ≤ p+1,
q + floor(m/2) ≤ p, p + ceil(m/2) ≤ q and either layer of size
at most three.
-/

namespace OMA.R_truncated_octahedron_clusters_most_contacts_R2_H2_R1
open Finset
open scoped Classical

/-- Gluing two interfaces gains two contacts except for a pair of
singletons. Adding a lone site upstairs also gains one until the
support can fit in the existing second layer. -/
def H1 : Prop :=
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  let L := fun A B : Finset (ℤ × ℤ) =>
    (C A A (1,0) + C A A (0,1) + C A A (1,-1)) +
    (C B A (0,0) + C B A (1,0) + C B A (0,1))
  ∀ A B X Y : Finset (ℤ × ℤ), 0 < A.card → (0 < X.card ∨ Y.card = 1) →
    ∃ M N : Finset (ℤ × ℤ), M.card = A.card + X.card ∧ N.card = B.card + Y.card ∧
      L A B + L X Y +
        (if X.card = 0 then
           if (B.card-A.card)^2 < 2*A.card+(B.card-A.card) then 1 else 0
         else if A.card+X.card=2 then 1 else 2) ≤ L M N

/-- The attainable scores are characterized by two integer tests,
independent of the size and geometry of the patches. -/
def H2 : Prop :=
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  let L := fun A B : Finset (ℤ × ℤ) =>
    (C A A (1,0) + C A A (0,1) + C A A (1,-1)) +
    (C B A (0,0) + C B A (1,0) + C B A (0,1))
  ∀ p q t m : ℕ, 0 < p → t < 3*p+3*q → t < 6*p →
    12*p ≤ m^2+3 → (∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) →
    let R := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
    let B := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
    let K := max m (min B ((9*R+13)/26))
    ((∃ A Z : Finset (ℤ × ℤ), A.card = p ∧ Z.card = q ∧ (t:ℝ) ≤ L A Z) ↔
      m ≤ B ∧ (12*p+3*(3*m-R)^2 ≤ m^2+3 ∨ 12*p+3*(3*K-R)^2 ≤ K^2+3))

/-- Bounds from the two shared-center graphs and the unit graphs.
No separation assumption between layers is needed here. -/
def H3 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  ∀ P Q : Finset (ℝ × ℝ), S P → S Q →
    ∃ e r m n : ℕ, E P P 1 = 2*(e:ℝ) ∧ E P Q (1/3) = (r:ℝ) ∧
      12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
      12*Q.card ≤ n^2+3 ∧ (∀ k : ℕ, 12*Q.card ≤ k^2+3 → n ≤ k) ∧
      e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
      3*r ≤ 6*Q.card+e ∧ 3*r+n ≤ 6*P.card+3*Q.card ∧
      2*r+m ≤ 3*P.card+3*Q.card ∧ 2*r+n ≤ 3*P.card+3*Q.card

/-- Remaining geometric inequality in the two narrow size ranges.
Only the case in which the first integer test fails is required. -/
def H4 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let V := fun P Q : Finset (ℝ × ℝ) =>
    0 < P.card ∧ S P ∧ S Q ∧ (∀ x ∈ P, ∀ y ∈ Q, 1/3 ≤ D x y)
  let U := fun P Q : Finset (ℝ × ℝ) => E P P 1 / 2 + E P Q (1/3)
  ∀ P Q : Finset (ℝ × ℝ), ∀ p q t m : ℕ,
    V P Q → P.card = p → Q.card = q → U P Q = (t:ℝ) →
    4 ≤ p → 4 ≤ q →
    12*p ≤ m^2+3 → (∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) →
    ((q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2)) →
    (∀ X Y, V X Y → X.card = p → Y.card = q → U X Y ≤ t) →
    (∀ X Y, V X Y → X.card = p → Y.card+1 = q →
      U X Y + (if (Y.card-p)^2 < 2*p+(Y.card-p) then 1 else 0) < t) →
    (∀ A B X Y, V A B → V X Y → A.card+X.card = p → B.card+Y.card = q →
      U A B + U X Y + 2 < t) →
    let R := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
    let B := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
    let K := max m (min B ((9*R+13)/26))
    m^2+3 < 12*p+3*(3*m-R)^2 → 12*p+3*(3*K-R)^2 ≤ K^2+3


lemma low_gap (p m R : ℕ) (h : 12*p ≤ m^2+3) (u : (R%2)=1)
    (big : m^2+3 < 12*p+3*(3*m-R)^2) : 2 ≤ 3*m-R := by
  by_contra! c
  rcases (show 3*m-R=0 ∨ 3*m-R=1 by omega) with v|v
  · rw [v] at big; omega
  have e : m = 2*(m/2) := by omega
  rw [v,e] at big
  rw [e] at h
  rw [mul_pow] at h big
  omega

lemma sizes (p q e r m n : ℕ) (hp : 0 < p)
    (u : 12*p ≤ m^2+3) (v : ∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k)
    (w : 12*q ≤ n^2+3) (s : e+m ≤ 3*p) (a : r ≤ 3*p) (b : r ≤ 3*q)
    (y : 3*r+n ≤ 6*p+3*q) (c : 2*r+m ≤ 3*p+3*q) (d : 2*r+n ≤ 3*p+3*q)
    (bad : m^2+3 < 12*p+3*(3*m-(min (8*p+4*q+2) (10*p+2*q)-(2*(e+r)+1)))^2) :
    4 ≤ p ∧ 4 ≤ q ∧
      ((q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2)) := by
  let R := min (8*p+4*q+2) (10*p+2*q)-(2*(e+r)+1)
  have t : 3 ≤ m := by
    by_contra! j
    have : m^2 ≤ 4 := by nlinarith
    omega
  have alt : R+2*(e+r)+1 = 8*p+4*q+2 ∨ R+2*(e+r)+1 = 10*p+2*q := by
    unfold R; omega
  change m^2+3 < 12*p+3*(3*m-R)^2 at bad
  have l := low_gap p m R u (by omega) bad
  have mid : q ≠ p+1 := by
    intro eq
    have j : 3*m-R ≤ 2 := by omega
    have nm : n ≤ m := by omega
    have : n^2 ≤ m^2 := Nat.pow_le_pow_left nm _
    have h : (3*m-R)^2 ≤ 4 := by nlinarith
    omega
  have gap : (q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2) := by omega
  have f : 4 ≤ p := by
    by_contra! he
    have h : m ≤ 6 := v 6 (by omega)
    have : q ≥ 4 := by omega
    have j : 7 ≤ n := by
      by_contra! hn
      have : n^2 ≤ 36 := by nlinarith
      omega
    omega
  refine ⟨f,?_,gap⟩
  by_contra! hn
  have p6 : p ≤ 6 := by
    by_contra! ht
    let k := 2*p-5
    have eq : k+5=2*p := by omega
    have hi : 12*p ≤ k^2+3 := by
      have g : 9 ≤ k := by omega
      nlinarith only [eq,g]
    have := v k hi
    omega
  have g : m ≤ 9 := v 9 (by omega)
  have k : (3*m-R)^2 ≤ 4 := by
    have : 3*m-R ≤ 2 := by omega
    nlinarith
  have : 9 ≤ m := by omega
  have : 81 ≤ m^2 := by nlinarith
  omega


section
variable (V : Finset (ℝ × ℝ) → Finset (ℝ × ℝ) → Prop)
variable (U : Finset (ℝ × ℝ) → Finset (ℝ × ℝ) → ℝ)
variable (L : Finset (ℤ × ℤ) → Finset (ℤ × ℤ) → ℝ)

/-- Integrality and the coarse contact bound suffice to take a maximizer.
No compactness or rigidity assumptions are necessary. -/
lemma maximal_pair
    (nums : ∀ X Y, V X Y → ∃ t : ℕ, U X Y = (t:ℝ) ∧ t ≤ 6*X.card)
    (P Q : Finset (ℝ × ℝ)) (ok : V P Q) :
    ∃ X Y, V X Y ∧ X.card=P.card ∧ Y.card=Q.card ∧
      ∀ A B, V A B → A.card=P.card → B.card=Q.card → U A B ≤ U X Y := by
  let S := {d : ℕ | ∃ X Y t, V X Y ∧ X.card=P.card ∧ Y.card=Q.card ∧
    U X Y = (t:ℕ) ∧ t+d=6*P.card}
  obtain ⟨a,ha,h⟩ := nums P Q ok
  obtain ⟨X,Y,t,o,x,y,e,u⟩ := Nat.sInf_mem (s := S) ⟨6*P.card-a,P,Q,a,ok,rfl,rfl,ha,by omega⟩
  refine ⟨X,Y,o,x,y,?_⟩
  intro A B k r s
  obtain ⟨w,hw,l⟩ := nums A B k
  have f := Nat.sInf_le (s := S) (m := 6*P.card-w) ⟨A,B,w,k,r,s,hw,by omega⟩
  rw [hw,e]
  exact_mod_cast (show w ≤ t by omega)

set_option maxHeartbeats 1000000 in
lemma compare_pair (pos : ∀ P Q, V P Q → 0 < P.card)
    (zero : L ∅ {(0,0)} = 0)
    (combine : ∀ A B X Y : Finset (ℤ × ℤ), 0 < A.card → (0 < X.card ∨ Y.card = 1) →
        ∃ M N : Finset (ℤ × ℤ), M.card = A.card + X.card ∧ N.card = B.card + Y.card ∧
          L A B + L X Y +
            (if X.card = 0 then
               if (B.card-A.card)^2 < 2*A.card+(B.card-A.card) then 1 else 0
             else if A.card+X.card=2 then 1 else 2) ≤ L M N)
    (arith : ∀ p q t m : ℕ, 0 < p → t < 3*p+3*q → t < 6*p →
        12*p ≤ m^2+3 → (∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) →
        let R := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
        let B := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
        let K := max m (min B ((9*R+13)/26))
        ((∃ A Z : Finset (ℤ × ℤ), A.card = p ∧ Z.card = q ∧ (t:ℝ) ≤ L A Z) ↔
          m ≤ B ∧ (12*p+3*(3*m-R)^2 ≤ m^2+3 ∨ 12*p+3*(3*K-R)^2 ≤ K^2+3)))
    (bounds : ∀ P Q : Finset (ℝ × ℝ), V P Q →
        ∃ e r m n : ℕ, U P Q = ((e+r:ℕ):ℝ) ∧
          12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
          12*Q.card ≤ n^2+3 ∧ (∀ k : ℕ, 12*Q.card ≤ k^2+3 → n ≤ k) ∧
          e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
          3*r ≤ 6*Q.card+e ∧ 3*r+n ≤ 6*P.card+3*Q.card ∧
          2*r+m ≤ 3*P.card+3*Q.card ∧ 2*r+n ≤ 3*P.card+3*Q.card)
    (core : ∀ P Q : Finset (ℝ × ℝ), ∀ p q t m : ℕ,
        V P Q → P.card = p → Q.card = q → U P Q = (t:ℝ) →
        4 ≤ p → 4 ≤ q →
        12*p ≤ m^2+3 → (∀ k : ℕ, 12*p ≤ k^2+3 → m ≤ k) →
        ((q+3 ≤ p ∧ p < q+m/2) ∨ (p+2 ≤ q ∧ q < p+(m+1)/2)) →
        (∀ X Y, V X Y → X.card = p → Y.card = q → U X Y ≤ t) →
        (∀ X Y, V X Y → X.card = p → Y.card+1 = q →
          U X Y + (if (Y.card-p)^2 < 2*p+(Y.card-p) then 1 else 0) < t) →
        (∀ A B X Y, V A B → V X Y → A.card+X.card = p → B.card+Y.card = q →
          U A B + U X Y + 2 < t) →
        let R := min (8*p+4*q+2) (10*p+2*q) - (2*t+1)
        let B := min (min (3*p+3*q-t) (6*p-t)) ((9*p+3*q-2*t)/3)
        let K := max m (min B ((9*R+13)/26))
        m^2+3 < 12*p+3*(3*m-R)^2 → 12*p+3*(3*K-R)^2 ≤ K^2+3) :
    ∀ P Q, V P Q → ∃ A B, A.card=P.card ∧ B.card=Q.card ∧ U P Q ≤ L A B := by
  have nums : ∀ P Q, V P Q → ∃ t : ℕ, U P Q = (t:ℝ) ∧ t ≤ 6*P.card := by
    intro P Q h
    obtain ⟨e,r,_,_,eq,_,_,_,_,a,b,_⟩ := bounds P Q h
    exact ⟨e+r,eq,by omega⟩
  suffices all : ∀ i : ℕ, ∀ P Q, V P Q → P.card+Q.card=i →
      ∃ A B, A.card=P.card ∧ B.card=Q.card ∧ U P Q ≤ L A B by
    exact fun P Q h => all _ P Q h rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro X Y k sum
    obtain ⟨P,Q,h,l,r,maxi⟩ := maximal_pair V U nums X Y k
    have better := maxi X Y k rfl rfl
    rw [← l,← r] at maxi sum
    have hp := pos P Q h
    obtain ⟨e,w,m,n,eq,u,v,d,_,a,b,c,_,z,s,j⟩ := bounds P Q h
    let t := e+w
    change U P Q = (t:ℝ) at eq
    have hm : 3 ≤ m := by
      by_contra! g
      have : m^2 ≤ 4 := by nlinarith
      omega
    have hu : t < 3*P.card+3*Q.card := by unfold t; omega
    have hv : t < 6*P.card := by unfold t; omega
    have test := (arith P.card Q.card t m hp hu hv u v).mpr
    have out : ∃ A B, A.card=P.card ∧ B.card=Q.card ∧ (t:ℝ) ≤ L A B := by
      by_contra no
      have fail := mt test no
      have cost : m ≤ min (min (3*P.card+3*Q.card-t) (6*P.card-t))
          ((9*P.card+3*Q.card-2*t)/3) := by unfold t; omega
      have bad : m^2+3 < 12*P.card+
          3*(3*m-(min (8*P.card+4*Q.card+2) (10*P.card+2*Q.card)-(2*t+1)))^2 :=
        lt_of_not_ge fun e => fail ⟨cost,Or.inl e⟩
      obtain ⟨p4,q4,gap⟩ := sizes _ _ _ _ _ _ hp u v d a b c z s j bad
      have small (A B) (o : V A B) (x : A.card+B.card < i) :
          ∃ M N, M.card=A.card ∧ N.card=B.card ∧ U A B ≤ L M N :=
        ih _ x A B o rfl
      apply fail
      refine ⟨cost,Or.inr (core P Q _ _ t m h rfl rfl eq p4 q4 u v gap
        (by rw [← eq]; exact maxi) ?_ ?_ bad)⟩
      · intro A B o pa qb
        obtain ⟨M,N,x,y,f⟩ := small A B o (by omega)
        obtain ⟨G,H,g,j',c'⟩ := combine M N ∅ {(0,0)} (by omega)
          (Or.inr (card_singleton _))
        rw [zero,add_zero,if_pos (card_empty : (∅ : Finset (ℤ × ℤ)).card=0),x,pa,y] at c'
        rw [card_empty] at g
        rw [card_singleton] at j'
        exact lt_of_not_ge fun he => no ⟨G,H,by omega,by omega,
          he.trans ((add_le_add f le_rfl).trans c')⟩
      · intro A B D F o o' pu qv
        have w' := pos A B o
        have z' := pos D F o'
        obtain ⟨M,N,x,y,f⟩ := small A B o (by omega)
        obtain ⟨I,J,x',y',f'⟩ := small D F o' (by omega)
        obtain ⟨G,H,g,j',u'⟩ := combine M N I J (by omega) (Or.inl (by omega))
        rw [if_neg (show I.card ≠ 0 by omega),if_neg (show M.card+I.card ≠ 2 by omega)] at u'
        exact lt_of_not_ge fun he => no ⟨G,H,by omega,by omega,
          he.trans ((add_le_add (add_le_add f f') le_rfl).trans u')⟩
    obtain ⟨A,B,y,z',f⟩ := out
    exact ⟨A,B,y.trans l,z'.trans r,better.trans (eq.le.trans f)⟩

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_truncated_octahedron_clusters_most_contacts_R2.H2 := by
  intro combine arith bounds core P Q hp a b c
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  let L := fun A B : Finset (ℤ × ℤ) =>
    (C A A (1,0) + C A A (0,1) + C A A (1,-1)) +
    (C B A (0,0) + C B A (1,0) + C B A (0,1))
  let V := fun P Q : Finset (ℝ × ℝ) =>
    0 < P.card ∧ S P ∧ S Q ∧ (∀ x ∈ P, ∀ y ∈ Q, 1/3 ≤ D x y)
  let U := fun P Q : Finset (ℝ × ℝ) => E P P 1 / 2 + E P Q (1/3)
  have num : ∀ P Q : Finset (ℝ × ℝ), V P Q →
        ∃ e r m n : ℕ, U P Q = ((e+r:ℕ):ℝ) ∧
          12*P.card ≤ m^2+3 ∧ (∀ k : ℕ, 12*P.card ≤ k^2+3 → m ≤ k) ∧
          12*Q.card ≤ n^2+3 ∧ (∀ k : ℕ, 12*Q.card ≤ k^2+3 → n ≤ k) ∧
          e+m ≤ 3*P.card ∧ r ≤ 3*P.card ∧ r ≤ 3*Q.card ∧
          3*r ≤ 6*Q.card+e ∧ 3*r+n ≤ 6*P.card+3*Q.card ∧
          2*r+m ≤ 3*P.card+3*Q.card ∧ 2*r+n ≤ 3*P.card+3*Q.card := by
    intro X Y h
    obtain ⟨e,r,m,n,l,k,u⟩ := bounds X Y h.2.1 h.2.2.1
    refine ⟨e,r,m,n,?_,u⟩
    change E X X 1 / 2 + E X Y (1/3) = _
    change E X X 1 = 2*(e:ℝ) at l
    change E X Y (1/3) = (r:ℝ) at k
    rw [l,k,Nat.cast_add]
    ring
  have hit := compare_pair V U L (fun _ _ h => h.1) (by simp [L,C]) combine arith num core
  exact hit P Q ⟨hp,a,b,c⟩


end OMA.R_truncated_octahedron_clusters_most_contacts_R2_H2_R1
