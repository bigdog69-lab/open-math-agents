import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Nat.Find

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
-- The definitions of wiener and ConnCubic follow Left to Solve (@vmancier).
/-
Cubic Wiener bounds from two remote vertices. The radius-three
deficit argument is related to Prizmic, arXiv 2612.04745, and to
the order 40 and 42 results of The Omega Institute (trureturing).
The additional estimate counts paths of length at most four in
both directions, charging three per missing third-shell vertex.
-/
namespace RemoteCubic
noncomputable def wiener {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (∑ u, ∑ v, G.dist u v) / 2

/-- A connected graph with all degrees equal to 3. -/
def ConnCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.Connected ∧ ∀ v, G.degree v = 3
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {x y z v u : Fin n}

def layer (G : SimpleGraph (Fin n)) (x : Fin n) (i : ℕ) (v : Fin n) : ℕ :=
  if G.dist x v = i then 1 else 0

def nb (G : SimpleGraph (Fin n)) (f : Fin n → ℕ) (v : Fin n) : ℕ :=
  ∑ u ∈ G.neighborFinset v, f u

theorem expand (G : SimpleGraph (Fin n)) (f : Fin n → ℕ) (v : Fin n) :
    nb G f v = ∑ u, if G.Adj v u then f u else 0 := by
  have e : G.neighborFinset v = univ.filter (G.Adj v) := by ext; simp
  rw [nb, e, sum_filter]

theorem swap (G : SimpleGraph (Fin n)) (f g : Fin n → ℕ) :
    ∑ v, f v * nb G g v = ∑ u, g u * nb G f u := by
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj v u
  · simp [h, h.symm, Nat.mul_comm]
  · have nh : ¬ G.Adj u v := fun a => h a.symm
    simp [h,nh]

theorem weight (G : SimpleGraph (Fin n)) (f : Fin n → ℕ) {v u : Fin n}
    (h : G.Adj v u) : f u ≤ nb G f v :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) ((G.mem_neighborFinset v u).mpr h)

theorem capacity (hc : ConnCubic G) (v : Fin n) : nb G (fun _ => 1) v = 3 := by
  simp only [nb, sum_const, smul_eq_mul, Nat.mul_one, card_neighborFinset_eq_degree]
  exact hc.2 v

theorem total (hc : ConnCubic G) (f : Fin n → ℕ) :
    ∑ v, nb G f v = 3 * ∑ v, f v := by
  simpa only [capacity hc, Nat.one_mul, ← sum_mul, Nat.mul_comm] using swap G (fun _ => 1) f

theorem first (hc : ConnCubic G) (x : Fin n) :
    ∑ v, layer G x 1 v = 3 := by
  simpa only [expand, layer, dist_eq_one_iff_adj] using capacity hc x

theorem zeroth (hc : ConnCubic G) (x : Fin n) :
    ∑ v, layer G x 0 v = 1 := by simp [layer, hc.1.dist_eq_zero_iff]

theorem step (hc : ConnCubic G) {x y : Fin n} (h : 0 < G.dist x y) :
    ∃ z, G.Adj x z ∧ G.dist z y + 1 = G.dist x y := by
  obtain ⟨p, hp⟩ := hc.1.exists_walk_length_eq_dist x y
  have firstLink : ∃ z, G.Adj x z ∧ G.dist z y + 1 ≤ G.dist x y := by
    cases p with
    | nil => simp at h
    | cons a p =>
      rw [Walk.length_cons] at hp
      exact ⟨_, a, (Nat.add_le_add_right (G.dist_le p) 1).trans hp.le⟩
  obtain ⟨z,a,le⟩ := firstLink
  refine ⟨z, a, ?_⟩
  have e := hc.1.dist_triangle (u := x) (v := z) (w := y)
  rw [dist_eq_one_iff_adj.mpr a] at e
  omega

theorem parent (hc : ConnCubic G) {x v : Fin n} {i : ℕ}
    (h : G.dist x v = i+1) : 1 ≤ nb G (layer G x i) v := by
  rw [dist_comm] at h
  obtain ⟨u,a,d⟩ := step hc (show 0 < G.dist v x by omega)
  have q := weight G (layer G x i) a
  have e : G.dist x u = i := by rw [dist_comm]; omega
  simpa only [layer, e, if_true] using q

theorem lipschitz (hc : ConnCubic G) (x : Fin n) {u v : Fin n} (h : G.Adj u v) :
    G.dist x u ≤ G.dist x v + 1 ∧ G.dist x v ≤ G.dist x u + 1 := by
  constructor
  · simpa only [dist_eq_one_iff_adj.mpr h.symm] using
      hc.1.dist_triangle (u := x) (v := v) (w := u)
  · simpa only [dist_eq_one_iff_adj.mpr h] using
      hc.1.dist_triangle (u := x) (v := u) (w := v)

theorem far (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (v : Fin n) :
    7 ≤ G.dist x v + G.dist y v := by
  rw [dist_comm (u := y) (v := v)]
  exact sep.trans hc.1.dist_triangle

def ball3 (G : SimpleGraph (Fin n)) (y v : Fin n) : ℕ :=
  if G.dist y v ≤ 3 then 1 else 0

def outer (G : SimpleGraph (Fin n)) (x y v : Fin n) : ℕ :=
  if 4 ≤ G.dist x v ∧ 4 ≤ G.dist y v then 1 else 0

def fee (G : SimpleGraph (Fin n)) (y v : Fin n) : ℕ :=
  ball3 G y v + nb G (ball3 G y) v

def cost (G : SimpleGraph (Fin n)) (y : Fin n) : Fin n → ℕ := nb G (fee G y)

theorem scaled (hc : ConnCubic G) {F : Fin n → ℕ} {c : ℕ}
    (h : ∀ w, G.Adj v w → F w ≤ c) : nb G F v ≤ 3*c := by
  have a := sum_le_sum (s := G.neighborFinset v)
    (f := F) (g := fun _ => c) fun w hw => h w ((mem_neighborFinset _ _ _).mp hw)
  simpa only [nb,sum_const,smul_eq_mul,card_neighborFinset_eq_degree,hc.2] using a

theorem forbidden (hc : ConnCubic G) (v : Fin n) (h : 5 ≤ G.dist y v) :
    fee G y v = 0 := by
  have a : nb G (ball3 G y) v ≤ 3 * 0 := by
    apply scaled hc
    intro w hw
    have b := lipschitz hc y hw
    simp [ball3, show ¬G.dist y w ≤ 3 by omega]
  simp [fee,ball3,show ¬G.dist y v ≤ 3 by omega,show nb G (ball3 G y) v = 0 by omega]

theorem nearFee (hc : ConnCubic G) (h : 4 ≤ G.dist y u)
    (e : G.Adj u v) : nb G (ball3 G y) v ≤ 2 := by
  have a : nb G (fun w => ball3 G y w + (if w = u then 1 else 0)) v ≤ 3 * 1 := by
    apply scaled hc
    intro w _
    unfold ball3
    by_cases p : w = u
    · subst w
      simp [show ¬G.dist y u ≤ 3 by omega]
    · simp only [if_neg p, Nat.add_zero]
      split <;> omega
  have m := (G.mem_neighborFinset v u).mpr e.symm
  simp only [nb,sum_add_distrib,sum_ite_eq',m,if_true] at a ⊢
  omega

theorem low (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (h : G.dist x u ≤ 1) :
    cost G y u = 0 := by
  have a : cost G y u ≤ 3 * 0 := by
    apply scaled hc
    intro v hv
    have b := lipschitz hc x hv
    have s := far hc sep v
    exact (forbidden hc v (by omega)).le
  omega

theorem mid (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (h : G.dist x u = 2) :
    cost G y u + 2 * nb G (layer G x 1) u + 2 * nb G (layer G x 2) u ≤ 6 := by
  have a : nb G (fun v => fee G y v + 2 * layer G x 1 v + 2 * layer G x 2 v) u ≤ 3 * 2 := by
    apply scaled hc
    intro v e
    have s := far hc sep v
    by_cases l : G.dist x v ≤ 2
    · rw [forbidden hc v (by omega)]
      unfold layer
      split_ifs <;> omega
    · have t := far hc sep u
      have b := lipschitz hc y e
      have c := nearFee hc (show 4 ≤ G.dist y u by omega) e
      simp only [fee, ball3, if_neg (show ¬G.dist y v ≤ 3 by omega),
        layer, if_neg (show G.dist x v ≠ 1 by omega), if_neg (show G.dist x v ≠ 2 by omega)]
      omega
  simpa only [nb, cost, sum_add_distrib, ← mul_sum] using a

theorem high (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (h : G.dist x u = 3) :
    cost G y u + 3 * nb G (layer G x 2) u ≤ 9 := by
  have a : nb G (fun v => fee G y v + 3 * layer G x 2 v) u ≤ 3 * 3 := by
    apply scaled hc
    intro v e
    have s := far hc sep v
    by_cases l : G.dist x v = 2
    · rw [forbidden hc v (by omega)]
      simp [layer,l]
    · have t := far hc sep u
      have c := nearFee hc (show 4 ≤ G.dist y u by omega) e
      simp only [fee, layer, if_neg l]
      have b : ball3 G y v ≤ 1 := by unfold ball3; split <;> omega
      omega
  simpa only [nb, cost, sum_add_distrib, ← mul_sum] using a

def goalset (G : SimpleGraph (Fin n)) (y t : Fin n) : ℕ :=
  layer G y 2 t + layer G y 3 t

def within (G : SimpleGraph (Fin n)) (y : Fin n) (r : ℕ) (v : Fin n) : ℕ :=
  ∑ t, if G.dist v t ≤ r then goalset G y t else 0

def hits (G : SimpleGraph (Fin n)) (x y : Fin n) : ℕ :=
  ∑ a, layer G x 1 a * within G y 4 a

theorem bounded {f g : Fin n → ℕ} {v : Fin n}
    (h : ∀ u, G.Adj v u → f u ≤ g u) : nb G f v ≤ nb G g v :=
  sum_le_sum fun u hu => h u ((mem_neighborFinset _ _ _).mp hu)

theorem moreHops (hc : ConnCubic G) (h : 4 ≤ G.dist y v) (i : ℕ) :
    within G y (i+1) v ≤ nb G (within G y i) v := by
  unfold within nb
  rw [sum_comm (s := G.neighborFinset v)]
  apply sum_le_sum
  intro t _
  by_cases e : G.dist v t ≤ i+1
  · rw [if_pos e]
    by_cases q : v = t
    · subst t
      simp [goalset,layer,show G.dist y v ≠ 2 by omega,show G.dist y v ≠ 3 by omega]
    · obtain ⟨w,hw,d⟩ := step hc (hc.1.pos_dist_of_ne q)
      have le : G.dist w t ≤ i := by omega
      have p := single_le_sum (s := G.neighborFinset v)
        (f := fun u => if G.dist u t ≤ i then goalset G y t else 0)
        (fun _ _ => Nat.zero_le _) ((G.mem_neighborFinset v w).mpr hw)
      simpa only [if_pos le] using p
  · rw [if_neg e]
    exact Nat.zero_le _

def shellCost (G : SimpleGraph (Fin n)) (x y v : Fin n) : ℕ :=
  layer G x 3 v * cost G y v

set_option maxHeartbeats 4000000 in
theorem hitSum (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) :
    hits G x y + 3 * ∑ u, layer G x 3 u ≤ 36 + ∑ u, shellCost G x y u := by
  have coast {x y : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (u : Fin n) :
      shellCost G x y u * nb G (layer G x 2) u + 3 * layer G x 3 u ≤
      3 * (layer G x 3 u * nb G (layer G x 2) u) + shellCost G x y u := by
    by_cases h : G.dist x u = 3
    · have q := high hc sep h
      have p := parent hc (show G.dist x u = 2+1 from h)
      simp only [shellCost,show layer G x 3 u = 1 by simp [layer,h],Nat.one_mul,Nat.mul_one]
      have cases : nb G (layer G x 2) u = 1 ∨ nb G (layer G x 2) u = 2 ∨ nb G (layer G x 2) u = 3 := by omega
      rcases cases with r|r|r <;> rw [r] <;> omega
    · simp [shellCost,layer,h]
  have reach4 {x y : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) :
      hits G x y ≤ ∑ z, within G y 3 z * nb G (layer G x 1) z := by
    rw [swap]
    apply sum_le_sum
    intro a _
    by_cases e : G.dist x a = 1
    · have p := far hc sep a
      exact Nat.mul_le_mul_left _ (moreHops hc (show 4 ≤ G.dist y a by omega) 3)
    · simp [layer,e]
  have inland {x y : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (z : Fin n) :
      within G y 3 z * nb G (layer G x 1) z + 3 * (layer G x 2 z * nb G (layer G x 3) z) +
        18 * layer G x 0 z ≤ 6 * nb G (layer G x 1) z + layer G x 2 z * nb G (shellCost G x y) z := by
    have firstHop (hc : ConnCubic G) (y v : Fin n) : within G y 1 v ≤ fee G y v := by
      have one : ∑ t, (if t = v then ball3 G y t else 0) = ball3 G y v := by simp
      rw [fee,expand,← one,← sum_add_distrib]
      unfold within
      apply sum_le_sum
      intro t _
      have m : goalset G y t ≤ ball3 G y t := by
        unfold goalset layer ball3
        split_ifs <;> omega
      by_cases hv : t = v
      · rw [if_pos hv]
        split_ifs <;> omega
      · rw [if_neg hv]
        by_cases e : G.dist v t ≤ 1
        · have ne : G.dist v t ≠ 0 := fun q => hv (hc.1.dist_eq_zero_iff.mp q).symm
          have adj := dist_eq_one_iff_adj.mp (show G.dist v t = 1 by omega)
          rw [if_pos e, if_pos adj]
          omega
        · rw [if_neg e]
          omega
    have reach2 {y u : Fin n} (hc : ConnCubic G) (h : 4 ≤ G.dist y u) :
        within G y 2 u ≤ cost G y u :=
      (moreHops hc h 1).trans (bounded fun v _ => firstHop hc y v)
    have reach3 {y z : Fin n} (hc : ConnCubic G) (h : 5 ≤ G.dist y z) :
        within G y 3 z ≤ nb G (cost G y) z := by
      refine (moreHops hc (show 4 ≤ G.dist y z by omega) 2).trans (bounded ?_)
      intro u e
      have a := lipschitz hc y e
      exact reach2 hc (by omega)
    have noHits {x y : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) : within G y 3 x = 0 := by
      unfold within
      apply sum_eq_zero
      intro t _
      by_cases e : G.dist x t ≤ 3
      · have p := far hc sep t
        simp [goalset,layer,show G.dist y t ≠ 2 by omega,show G.dist y t ≠ 3 by omega]
      · simp [e]
    have oneCost {x y z : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (h : G.dist x z = 1) :
        nb G (cost G y) z + 4 * nb G (layer G x 1) z ≤ 8 := by
      have p := parent hc (show G.dist x z = 0+1 from h)
      have a : nb G (fun u => cost G y u + 4 * layer G x 1 u + 4 * layer G x 0 u) z ≤ 3 * 4 := by
        apply scaled hc
        intro u e
        have near := lipschitz hc x e
        by_cases b : G.dist x u ≤ 1
        · rw [low hc sep b]
          unfold layer
          split_ifs <;> omega
        · have q : G.dist x u = 2 := by omega
          have w := mid hc sep q
          have r := parent hc (show G.dist x u = 1+1 from q)
          simp only [layer,q,show (2:ℕ) ≠ 1 by decide,show (2:ℕ) ≠ 0 by decide,if_false]
          omega
      simp only [nb,cost,sum_add_distrib,← mul_sum] at a p ⊢
      omega
    have twoCost {x y z : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (h : G.dist x z = 2) :
        nb G (cost G y) z + 6 * nb G (layer G x 1) z ≤ 18 ∧
        nb G (cost G y) z + 3 * nb G (layer G x 1) z + 3 * nb G (layer G x 3) z ≤
          9 + nb G (shellCost G x y) z := by
      have localBounds (u : Fin n) (e : G.Adj z u) :
          cost G y u + 6 * layer G x 1 u ≤ 6 ∧
          cost G y u + 3 * layer G x 1 u + 3 * layer G x 3 u ≤ 3 + shellCost G x y u := by
        have near := lipschitz hc x e
        have split : G.dist x u = 1 ∨ G.dist x u = 2 ∨ G.dist x u = 3 := by omega
        rcases split with b | b | b
        · simp [layer,b,shellCost,low hc sep b.le]
        · have q := mid hc sep b
          have p := parent hc (show G.dist x u = 1+1 from b)
          have r : 1 ≤ nb G (layer G x 2) u := by
            simpa only [layer,h,if_true] using weight G (layer G x 2) e.symm
          have lw : cost G y u ≤ 2 := by omega
          simp [layer,b,shellCost]
          omega
        · have q := high hc sep b
          have p := parent hc (show G.dist x u = 2+1 from b)
          have lw : cost G y u ≤ 6 := by omega
          simp [layer,b,shellCost,lw,Nat.add_comm]
      have ha : nb G (fun u => cost G y u + 6 * layer G x 1 u) z ≤ 3 * 6 :=
        scaled hc fun u e => (localBounds u e).1
      have hb : nb G (fun u => cost G y u + 3 * layer G x 1 u + 3 * layer G x 3 u) z ≤
          nb G (fun u => 3 + shellCost G x y u) z :=
        bounded fun u e => (localBounds u e).2
      simp only [nb, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul,
        card_neighborFinset_eq_degree, hc.2] at ha hb ⊢
      exact ⟨ha,hb⟩
    have sepz := far hc sep z
    by_cases h : G.dist x z = 0
    · have t := hc.1.dist_eq_zero_iff.mp h
      subst z
      have d : nb G (layer G x 1) x = 3 := by
        rw [expand]
        rw [← first hc x]
        refine sum_congr rfl fun u _ => ?_
        by_cases e : G.Adj x u <;> simp [layer, dist_eq_one_iff_adj,e]
      rw [noHits hc sep,d]
      simp [layer]
    have p := reach3 hc (y := y) (z := z)
    by_cases h1 : G.dist x z = 1
    · have c := oneCost hc sep h1
      have q := p (by omega)
      simp only [show layer G x 2 z = 0 by simp [layer,h1],
        show layer G x 0 z = 0 by simp [layer,h1],
        Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
      by_cases r : nb G (layer G x 1) z = 0
      · simp [r]
      exact Nat.mul_le_mul_right _ (by omega)
    by_cases h2 : G.dist x z = 2
    · have ⟨c,d⟩ := twoCost hc sep h2
      have k := parent hc (show G.dist x z = 1+1 from h2)
      have q := p (by omega)
      simp only [show layer G x 2 z = 1 by simp [layer,h2],
        show layer G x 0 z = 0 by simp [layer,h2],Nat.one_mul,Nat.mul_zero,Nat.add_zero]
      have cases : nb G (layer G x 1) z = 1 ∨ nb G (layer G x 1) z = 2 ∨ nb G (layer G x 1) z = 3 := by omega
      rcases cases with r|r|r <;> rw [r] <;> omega
    have k : nb G (layer G x 1) z = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply scaled hc (c := 0)
      intro u e
      have q := lipschitz hc x e
      simp [layer,show G.dist x u ≠ 1 by omega]
    rw [k]
    simp [layer,h,h2]
  have a := sum_le_sum (s := univ) (fun z _ => inland hc sep z)
  have b := sum_le_sum (s := univ) (fun u _ => coast hc sep u)
  have c := reach4 hc sep
  simp only [sum_add_distrib, ← mul_sum, zeroth hc x, total hc, first hc x] at a b
  rw [swap G (layer G x 2) (layer G x 3), swap G (layer G x 2) (shellCost G x y)] at a
  omega

def extra (G : SimpleGraph (Fin n)) (x y v : Fin n) : ℕ :=
  outer G x y v * (G.dist x v - 4)

theorem shellFee (hc : ConnCubic G) (h : 4 ≤ G.dist y v) :
    fee G y v = nb G (layer G y 3) v := by
  unfold fee
  rw [show ball3 G y v = 0 by simp [ball3,show ¬G.dist y v ≤ 3 by omega], Nat.zero_add]
  apply sum_congr rfl
  intro u hu
  have p := lipschitz hc y ((G.mem_neighborFinset v u).mp hu)
  unfold ball3 layer
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem bridge (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (v : Fin n) :
    nb G (layer G x 3) v * fee G y v + nb G (layer G y 3) v * fee G x v +
      2 * (layer G x 3 v * nb G (outer G x y) v) + 2 * (layer G y 3 v * nb G (outer G x y) v) +
      2 * outer G x y v ≤
    4 * layer G x 3 v + 4 * layer G y 3 v +
      2 * (outer G x y v * nb G (layer G x 3) v) + 2 * (outer G x y v * nb G (layer G y 3) v) +
      extra G x y v + extra G y x v := by
  have paired {a b o f : ℕ} (h : a+b+o ≤ 2) (d : f+b+o = 4) :
      a*b + b*f + 2*o ≤ 4 := by
    have q : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases q with r|r|r <;> subst b <;> omega
  have exterior {a b : ℕ} (h : a+b ≤ 3) (d : 1 ≤ a+b) :
      a*b + b*a + 2 ≤ 2*a + 2*b := by
    have q : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases q with r|r|r|r <;> subst b <;> omega
  have flip (G : SimpleGraph (Fin n)) (x y : Fin n) : outer G y x = outer G x y := by
    funext v
    simp [outer,and_comm]
  have shellBudget {x y v : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (h : G.dist x v = 3) :
      nb G (layer G x 3) v * fee G y v + nb G (layer G y 3) v * fee G x v +
        2 * nb G (outer G x y) v ≤ 4 := by
    have s := far hc sep v
    have a : nb G (fun u => layer G x 3 u + layer G y 3 u + outer G x y u + layer G x 2 u) v ≤ 3 * 1 := by
      apply scaled hc
      intro u _
      have p := far hc sep u
      unfold outer layer
      split_ifs <;> omega
    have b : nb G (fun u => ball3 G x u + layer G y 3 u + outer G x y u) v = 3 := by
      refine Eq.trans ?_ (capacity hc v)
      apply sum_congr rfl
      intro u hu
      have p := far hc sep u
      have d := lipschitz hc y ((mem_neighborFinset _ _ _).mp hu)
      dsimp only [ball3, layer, outer]
      split_ifs <;> omega
    rw [shellFee hc (show 4 ≤ G.dist y v by omega)]
    have p := parent hc (show G.dist x v = 2+1 from h)
    apply paired
    · simp only [nb,sum_add_distrib] at a p ⊢
      omega
    · have e : ball3 G x v = 1 := by simp [ball3,h]
      simp only [fee, e, nb, sum_add_distrib] at b ⊢
      omega
  have outBudget {x y v : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y)
      (h : 4 ≤ G.dist x v) (k : 4 ≤ G.dist y v) :
      nb G (layer G x 3) v * fee G y v + nb G (layer G y 3) v * fee G x v + 2 ≤
        2 * nb G (layer G x 3) v + 2 * nb G (layer G y 3) v + (G.dist x v - 4) + (G.dist y v - 4) := by
    rw [shellFee hc h,shellFee hc k]
    have a : nb G (fun u => layer G x 3 u + layer G y 3 u) v ≤ 3 * 1 := by
      apply scaled hc
      intro u _
      have p := far hc sep u
      unfold layer
      split_ifs <;> omega
    have b : nb G (layer G x 3) v + nb G (layer G y 3) v ≤ 3 := by
      simpa only [nb,sum_add_distrib] using a
    by_cases l : 1 ≤ nb G (layer G x 3) v + nb G (layer G y 3) v
    · have r := exterior b l
      omega
    have p : G.dist x v ≠ 4 := by
      intro e
      have r := parent hc (show G.dist x v = 3+1 from e)
      omega
    have q : G.dist y v ≠ 4 := by
      intro e
      have r := parent hc (show G.dist y v = 3+1 from e)
      omega
    rw [show nb G (layer G x 3) v = 0 by omega]
    omega
  have p := far hc sep v
  have rev : 7 ≤ G.dist y x := by rw [dist_comm]; exact sep
  by_cases h : G.dist x v ≤ 2
  · have d := forbidden hc v (show 5 ≤ G.dist y v by omega)
    have q := shellFee hc (show 4 ≤ G.dist y v by omega)
    have b : nb G (layer G y 3) v = 0 := q.symm.trans d
    have o : outer G x y v = 0 := by simp [outer,show ¬4 ≤ G.dist x v by omega]
    simp only [show layer G x 3 v = 0 by simp [layer,show G.dist x v ≠ 3 by omega],
      show layer G y 3 v = 0 by simp [layer,show G.dist y v ≠ 3 by omega],d,b,o,Nat.zero_mul,Nat.mul_zero]
    omega
  by_cases k : G.dist y v ≤ 2
  · have d := forbidden hc v (show 5 ≤ G.dist x v by omega)
    have q := shellFee hc (show 4 ≤ G.dist x v by omega)
    have b : nb G (layer G x 3) v = 0 := q.symm.trans d
    have o : outer G x y v = 0 := by simp [outer,show ¬4 ≤ G.dist y v by omega]
    simp only [show layer G x 3 v = 0 by simp [layer,show G.dist x v ≠ 3 by omega],
      show layer G y 3 v = 0 by simp [layer,show G.dist y v ≠ 3 by omega],d,b,o,Nat.zero_mul,Nat.mul_zero]
    omega
  by_cases a : G.dist x v = 3
  · have q := shellBudget hc sep a
    simp only [show layer G x 3 v = 1 by simp [layer,a],show layer G y 3 v = 0 by simp [layer,show G.dist y v ≠ 3 by omega],
      show outer G x y v = 0 by simp [outer,a],Nat.zero_mul,Nat.one_mul,Nat.mul_zero]
    omega
  by_cases b : G.dist y v = 3
  · have q := shellBudget hc rev b
    rw [flip G x y] at q
    simp only [show layer G y 3 v = 1 by simp [layer,b],show layer G x 3 v = 0 by simp [layer,a],
      show outer G x y v = 0 by simp [outer,b],Nat.zero_mul,Nat.one_mul,Nat.mul_zero]
    omega
  have q := outBudget hc sep (show 4 ≤ G.dist x v by omega) (show 4 ≤ G.dist y v by omega)
  have o : outer G x y v = 1 := by simp [outer,show 4 ≤ G.dist x v by omega,show 4 ≤ G.dist y v by omega]
  simp only [show layer G y 3 v = 0 by simp [layer,b],show layer G x 3 v = 0 by simp [layer,a],
    extra,flip G x y,o,Nat.zero_mul,Nat.one_mul,Nat.mul_zero]
  omega

theorem coupled (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) :
    hits G x y + hits G y x + 2 * ∑ v, outer G x y v ≤
      72 + (∑ v, layer G x 3 v) + (∑ v, layer G y 3 v) +
      (∑ v, extra G x y v) + ∑ v, extra G y x v := by
  have pullThird (G : SimpleGraph (Fin n)) (x y : Fin n) :
      ∑ v, nb G (layer G x 3) v * fee G y v = ∑ u, shellCost G x y u := by
    unfold shellCost cost
    rw [swap]
    exact sum_congr rfl fun _ _ => Nat.mul_comm _ _
  have a := sum_le_sum (s := univ) (fun v _ => bridge hc sep v)
  simp only [sum_add_distrib, ← mul_sum, pullThird] at a
  rw [swap G (layer G x 3) (outer G x y),swap G (layer G y 3) (outer G x y)] at a
  have p := hitSum hc sep
  have r := hitSum hc (show 7 ≤ G.dist y x by rw [dist_comm]; exact sep)
  omega

def miss (G : SimpleGraph (Fin n)) (y v t : Fin n) : ℕ :=
  if G.dist v t ≤ 4 then 0 else goalset G y t

def charge (G : SimpleGraph (Fin n)) (x y v t : Fin n) : ℕ :=
  layer G x 0 v * (3 * layer G y 0 t + 4 * layer G y 1 t + 2 * layer G y 2 t +
    2 * extra G x y t) +
  layer G x 1 v * (layer G y 1 t + 2 * miss G y v t)

set_option maxHeartbeats 4000000 in
theorem allowed (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (v t : Fin n) :
    charge G x y v t + charge G y x v t + charge G x y t v + charge G y x t v ≤
    2 * (G.dist v t - 4) := by
  have zeroRow (G : SimpleGraph (Fin n)) (x y v t : Fin n) (h : 2 ≤ G.dist x v) :
      charge G x y v t = 0 := by
    simp [charge,layer,show G.dist x v ≠ 0 by omega,show G.dist x v ≠ 1 by omega]
  have zeroCol {x y u : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (v : Fin n)
      (h : G.dist x u ≤ 3) : charge G x y v u = 0 := by
    have s := far hc sep u
    simp [charge,miss,goalset,layer,extra,outer,show ¬4 ≤ G.dist x u by omega,
      show G.dist y u ≠ 0 by omega,show G.dist y u ≠ 1 by omega,
      show G.dist y u ≠ 2 by omega,show G.dist y u ≠ 3 by omega]
  have orderedCharge {x y : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y)
      (v t : Fin n) (h : G.dist x v ≤ G.dist y t) :
      charge G x y v t + charge G y x t v ≤ 2 * (G.dist v t - 4) := by
    have d : 7 ≤ G.dist x v + G.dist v t + G.dist y t := by
      have p := far hc sep t
      have q := hc.1.dist_triangle (u := x) (v := v) (w := t)
      omega
    by_cases a : 2 ≤ G.dist x v
    · rw [zeroRow G x y v t a,zeroRow G y x t v (by omega)]
      omega
    have z : extra G y x v = 0 := by
      simp [extra,outer,show ¬4 ≤ G.dist x v by omega]
    by_cases b : G.dist x v = 0
    · have eq : G.dist x t = G.dist v t := by rw [hc.1.dist_eq_zero_iff.mp b]
      have m : miss G x t v = 0 := by simp [miss,goalset,layer,b]
      rw [charge,charge,z,m]
      simp only [layer,b,extra,outer,eq, Nat.zero_ne_one,show (0:ℕ) ≠ 2 by decide,if_false,if_true,Nat.zero_mul,Nat.one_mul]
      split_ifs <;> omega
    have e : G.dist x v = 1 := by omega
    have m : miss G x t v = 0 := by simp [miss,goalset,layer,e]
    rw [charge,charge,z,m]
    simp only [layer,e,show (1:ℕ) ≠ 0 by decide,if_false,if_true,Nat.zero_mul,Nat.one_mul]
    unfold miss goalset layer
    split_ifs <;> omega
  have directed {x y : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (v t : Fin n) :
      charge G x y v t + charge G y x t v ≤ 2 * (G.dist v t - 4) := by
    rcases le_total (G.dist x v) (G.dist y t) with a|a
    · exact orderedCharge hc sep v t a
    · rw [Nat.add_comm,dist_comm]
      exact orderedCharge hc (show 7 ≤ G.dist y x by rw [dist_comm]; exact sep) t v a
  have h := directed hc sep v t
  have rev : 7 ≤ G.dist y x := by rw [dist_comm]; exact sep
  have k := directed hc rev v t
  have p := far hc sep v
  have q := far hc sep t
  by_cases a : G.dist x v ≤ 3
  · rw [zeroRow G y x v t (by omega),zeroCol hc sep t a]
    omega
  by_cases b : G.dist y t ≤ 3
  · rw [zeroRow G x y t v (by omega),zeroCol hc rev v b]
    omega
  rw [zeroRow G x y v t (by omega),zeroRow G y x t v (by omega)]
  omega

set_option maxHeartbeats 4000000 in
theorem excess (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) :
    4*n + 4 * (∑ t, layer G x 2 t) + 4 * (∑ t, layer G y 2 t) ≤
      128 + ∑ v, ∑ t, (G.dist v t - 4) := by
  have rowCount (hc : ConnCubic G) (x y v : Fin n) :
      (∑ t, charge G x y v t) + 2 * (layer G x 1 v * within G y 4 v) =
        layer G x 0 v * (15 + 2 * (∑ t, layer G y 2 t) + 2 * ∑ t, extra G x y t) +
        layer G x 1 v * (3 + 2 * ((∑ t, layer G y 2 t) + ∑ t, layer G y 3 t)) := by
    have e : (∑ t, miss G y v t) + within G y 4 v =
        (∑ t, layer G y 2 t) + ∑ t, layer G y 3 t := by
      unfold within
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      unfold miss goalset
      split <;> omega
    simp only [charge, sum_add_distrib, ← mul_sum, zeroth hc, first hc]
    rw [← e,Nat.mul_add 2 (∑ t, miss G y v t), ← Nat.add_assoc 3,
        Nat.mul_left_comm 2 (layer G x 1 v)]
    simp only [Nat.mul_add]
    omega
  have sumCount (hc : ConnCubic G) (x y : Fin n) :
      (∑ v, ∑ t, charge G x y v t) + 2 * hits G x y =
        24 + 8 * (∑ t, layer G y 2 t) + 6 * (∑ t, layer G y 3 t) + 2 * ∑ t, extra G x y t := by
    have a := sum_congr (s₁ := univ) rfl (fun v _ => rowCount hc x y v)
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum, zeroth hc, first hc] at a
    unfold hits
    omega
  have order {x y : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) :
      8 + (∑ v, layer G x 2 v) + (∑ v, layer G y 2 v) + (∑ v, layer G x 3 v) +
        (∑ v, layer G y 3 v) + (∑ v, outer G x y v) = n := by
    have ball (z v : Fin n) : layer G z 0 v + layer G z 1 v + layer G z 2 v + layer G z 3 v =
        ball3 G z v := by
      unfold layer ball3
      split_ifs <;> omega
    have h (v : Fin n) : layer G x 0 v + layer G x 1 v + layer G y 0 v + layer G y 1 v +
        layer G x 2 v + layer G y 2 v + layer G x 3 v + layer G y 3 v + outer G x y v = 1 := by
      have p := far hc sep v
      have r : ball3 G x v + ball3 G y v + outer G x y v = 1 := by
        unfold ball3 outer
        split_ifs <;> omega
      have a := ball x v
      have b := ball y v
      omega
    have a := sum_congr (s₁ := univ) rfl (fun v _ => h v)
    simp only [sum_add_distrib, zeroth hc, first hc, sum_const, smul_eq_mul, Nat.mul_one,
      card_univ,Fintype.card_fin] at a
    omega
  have a := sum_le_sum (s := univ) fun v _ =>
    sum_le_sum (s := univ) fun t _ => allowed hc sep v t
  simp only [sum_add_distrib, ← mul_sum] at a
  rw [sum_comm (f := fun v t => charge G x y t v),
    sum_comm (f := fun v t => charge G y x t v)] at a
  have p := sumCount hc x y
  have r := sumCount hc y x
  have b := order hc sep
  have c := coupled hc sep
  omega

def size (G : SimpleGraph (Fin n)) (x : Fin n) (i : ℕ) : ℕ := ∑ v, layer G x i v

theorem third (hc : ConnCubic G) (x : Fin n) : size G x 3 ≤ 2 * size G x 2 := by
  have a (v : Fin n) :
      layer G x 3 v + layer G x 1 v * nb G (layer G x 2) v ≤ nb G (layer G x 2) v := by
    by_cases h : G.dist x v = 3
    · rw [show layer G x 3 v = 1 by simp [layer,h],show layer G x 1 v = 0 by simp [layer,h]]
      simpa only [Nat.zero_mul,Nat.add_zero] using parent hc (show G.dist x v = 2+1 from h)
    by_cases b : G.dist x v = 1
    · simp [layer,b]
    · simp [layer,h,b]
  have b (v : Fin n) : layer G x 2 v ≤ layer G x 2 v * nb G (layer G x 1) v := by
    by_cases h : G.dist x v = 2
    · rw [show layer G x 2 v = 1 by simp [layer,h],Nat.one_mul]
      exact parent hc (show G.dist x v = 1+1 from h)
    · simp [layer,h]
  have t := sum_le_sum (s := univ) fun v _ => a v
  have u := sum_le_sum (s := univ) fun v _ => b v
  rw [sum_add_distrib, swap, total hc] at t
  unfold size
  omega

def saving (G : SimpleGraph (Fin n)) (x : Fin n) : ℕ := 24 - (2*size G x 2 + size G x 3)

theorem save (hc : ConnCubic G) (x : Fin n) :
    24 ≤ saving G x + 4 * size G x 2 := by
  have t := third hc x
  unfold saving
  omega

set_option maxHeartbeats 4000000 in
theorem baseline (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) :
    4*n*n + (∑ v, ∑ t, (G.dist v t - 4)) + saving G x + saving G y ≤
      2 * wiener G + 37*n := by
  have row (hc : ConnCubic G) (v : Fin n) :
      (∑ t, G.dist v t) + 13 + 2 * size G v 2 + size G v 3 = 4*n + ∑ t, (G.dist v t - 4) := by
    have h (t : Fin n) :
        G.dist v t + 4 * layer G v 0 t + 3 * layer G v 1 t + 2 * layer G v 2 t + layer G v 3 t =
          4 + (G.dist v t - 4) := by unfold layer; split_ifs <;> omega
    have a := sum_congr (s₁ := univ) rfl fun t _ => h t
    simp only [sum_add_distrib, ← mul_sum, zeroth hc, first hc, sum_const, smul_eq_mul,
      card_univ,Fintype.card_fin] at a
    unfold size
    omega
  have counted (G : SimpleGraph (Fin n)) :
      ∑ v, ∑ t, G.dist v t = 2 * wiener G := by
    let f : Fin n → Fin n → ℕ := fun v t => if v < t then G.dist v t else 0
    have h (v t : Fin n) : G.dist v t = f v t + f t v := by
      rcases lt_trichotomy v t with a|a|a
      · simp [f,a,not_lt_of_ge a.le]
      · subst t
        simp [f]
      · simp [f,a,not_lt_of_ge a.le,dist_comm (u := v) (v := t)]
    have e := sum_congr (s₁ := univ) rfl fun v _ =>
      sum_congr (s₁ := univ) rfl fun t _ => h v t
    simp only [sum_add_distrib] at e
    rw [sum_comm (f := fun v t => f t v)] at e
    unfold wiener
    rw [e, ← Nat.two_mul,Nat.mul_div_cancel_left _ (by decide)]
  have second (hc : ConnCubic G) (x : Fin n) : size G x 2 ≤ 6 := by
    have a (v : Fin n) : 3 * layer G x 0 v + layer G x 2 v ≤ nb G (layer G x 1) v := by
      by_cases h : G.dist x v = 0
      · have e := hc.1.dist_eq_zero_iff.mp h
        subst v
        have d : nb G (layer G x 1) x = 3 := by
          rw [expand,← first hc x]
          refine sum_congr rfl fun u _ => ?_
          by_cases p : G.Adj x u <;> simp [layer, dist_eq_one_iff_adj,p]
        rw [d]
        simp [layer]
      by_cases b : G.dist x v = 2
      · rw [show layer G x 0 v = 0 by simp [layer,h], show layer G x 2 v = 1 by simp [layer,b]]
        simpa only [Nat.mul_zero,Nat.zero_add] using parent hc (show G.dist x v = 1+1 from b)
      · simp [layer,h,b]
    have t := sum_le_sum (s := univ) fun v _ => a v
    simp only [sum_add_distrib, ← mul_sum, zeroth hc, total hc, first hc] at t
    unfold size
    omega
  have rowLower {x y : Fin n} (hc : ConnCubic G) (sep : 7 ≤ G.dist x y) (v : Fin n) :
      4*n + (∑ t, (G.dist v t - 4)) + layer G x 0 v * saving G x + layer G y 0 v * saving G y ≤
      (∑ t, G.dist v t) + 37 := by
    have p := row hc v
    have r := third hc v
    have q := second hc v
    have t := far hc sep v
    by_cases e : x = v
    · subst x
      rw [show layer G v 0 v = 1 by simp [layer],show layer G y 0 v = 0 by
        simp [layer,show G.dist y v ≠ 0 by rw [dist_comm]; omega]]
      unfold saving
      omega
    by_cases f : y = v
    · subst y
      rw [show layer G v 0 v = 1 by simp [layer],show layer G x 0 v = 0 by
        simp [layer,show G.dist x v ≠ 0 by omega]]
      unfold saving
      omega
    rw [show layer G x 0 v = 0 by simp [layer,hc.1.dist_eq_zero_iff,e],
        show layer G y 0 v = 0 by simp [layer,hc.1.dist_eq_zero_iff,f]]
    omega
  have a := sum_le_sum (s := univ) fun v _ => rowLower hc sep v
  simp only [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin,
    ← sum_mul, zeroth hc, Nat.one_mul, counted] at a
  rw [Nat.mul_comm n (4*n)] at a
  omega
end

/-- For diameter at least seven, W is at least n(4n-37)/2 + 2n - 40. -/
theorem lower {n : ℕ} {G : SimpleGraph (Fin n)} (hc : ConnCubic G) (hd : 7 ≤ G.diam) :
    4*n*n + 4*n ≤ 2 * wiener G + 37*n + 80 := by
  have : Nonempty (Fin n) := hc.1.nonempty
  obtain ⟨x,y,d⟩ := exists_dist_eq_diam (G := G)
  have sep := hd.trans d.ge
  have a := baseline hc sep
  have b := excess hc sep
  have c := save hc x
  have p := save hc y
  unfold size at c p
  omega
end RemoteCubic
