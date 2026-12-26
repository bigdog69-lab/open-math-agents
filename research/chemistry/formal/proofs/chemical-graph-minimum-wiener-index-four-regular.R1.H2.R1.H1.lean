import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1

-- Credit: @bigdog69-lab
-- Parent decomposition by @mrjohnson27. Related work by Ke, DOI 10.5281/zenodo.25622437.


namespace Carbon

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

abbrev Table := Nat → Nat → Nat
def deg (n : Nat) (g : Table) (x : Nat) := tot n (fun y => if g x y = 1 then 1 else 0)
def total (n : Nat) (g : Table) := tot n (fun x => tot n (g x))
def bnd (n : Nat) : Nat :=
  if n ≤ 15 then 2*(n*n) - 6*n + 2 else
  if n = 16 then 422 else
  if n = 17 then 496 else 3*(n*n) - 23*n + 10

structure Input (n : Nat) (g : Table) : Prop where
  zero : ∀ x, x < n → ∀ y, y < n → (g x y = 0 ↔ x = y)
  symm : ∀ x, x < n → ∀ y, y < n → g x y = g y x
  two : ∀ x, x < n → ∀ y, y < n → g x y = 2 →
    ∃ z, z < n ∧ g x z = 1 ∧ g z y = 1
  cap : ∀ x, x < n → deg n g x ≤ 4
  clique : ∀ x, x < n → ∀ y, y < n → deg n g x < 4 → deg n g y < 4 → x ≠ y → g x y = 1
  deficit : (tot n (fun x => 4 - deg n g x) = 2 ∨ tot n (fun x => 4 - deg n g x) = 4)
  positive : ∀ x, x < n → 0 < deg n g x
  three : ∀ x, x < n → ∀ y, y < n → g x y = 3 → ∃ z, z < n ∧ g x z = 1 ∧ g z y = 2
  tri : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n → g x y = 1 → g y z = 1 → g x z ≤ 2
  step : ∀ x, x < n → ∀ y, y < n → x ≠ y → ∃ z, z < n ∧ g x z = 1 ∧ g z y < g x y
end Carbon

-- Lower

namespace Carbon
namespace Low

theorem mono {n} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    tot n f ≤ tot n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tot,tot]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem teq {n} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    tot n f = tot n g := by
  exact Nat.le_antisymm (mono fun i hi => Nat.le_of_eq (h i hi)) (mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem tplus (n) (f g : Nat → Nat) :
    tot n (fun i => f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot, ih]; omega

theorem tc (n c : Nat) : tot n (fun _ => c) = c*n := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp [tot,ih,Nat.mul_succ]

theorem tscale (n k) (f : Nat → Nat) :
    tot n (fun i => k * f i) = k * tot n f := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp only [tot, ih, Nat.mul_add]

def pt (i j : Nat) : Nat := if j = i then 1 else 0

theorem single {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    tot n (fun j => pt i j * f j) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tot]
    by_cases e : i = n
    · subst i
      have hz : tot n (fun j => pt n j * f j) = tot n (fun _ => 0) := by
        apply teq
        intro j hj
        simp [pt, Nat.ne_of_lt hj]
      rw [hz,tc]
      simp [pt]
    · rw [ih (by omega)]
      simp [pt,Ne.symm e]

theorem point {n i} (hi : i < n) : tot n (pt i) = 1 := by
  simpa using single hi (fun _ => 1)

theorem term {n i} (hi : i < n) (f : Nat → Nat) :
    f i ≤ tot n f := by
  have h : tot n (fun j => pt i j * f j) ≤ tot n f := by
    apply mono
    intro j hj
    unfold pt
    split <;> simp
  rw [single hi] at h
  exact h

theorem flip (n m : Nat) (f : Table) :
    tot n (fun i => tot m (f i)) = tot m (fun j => tot n (fun i => f i j)) := by
  induction n with
  | zero => simp [tot,tc]
  | succ n ih =>
    simp only [tot,ih,tplus]

def adj (g : Table) (x y : Nat) : Nat := if g x y = 1 then 1 else 0
def far (g : Table) (x y : Nat) : Nat := if 3 ≤ g x y then 1 else 0
def miss (n : Nat) (g : Table) (x : Nat) := tot n (far g x)

variable {n : Nat} {g : Table}

/-- A vertex counts itself, its far vertices, and all length-one and
length-two walks, omitting the degree-many immediate returns. -/
theorem walks (h : Input n g) {x} (hx : x < n) :
    n ≤ 1 + miss n g x + tot n (fun y => adj g x y * deg n g y) := by
  let f : Table := fun z y => adj g x y * (pt y z + adj g y z)
  have hcount : tot n (fun z => 1 + deg n g x * pt x z) ≤
      tot n (fun z => 1 * pt x z + far g x z + tot n (f z)) := by
    apply mono
    intro z hz
    by_cases e : z = x
    · subst z
      have he : tot n (f x) = deg n g x := by
        unfold deg
        apply teq
        intro y hy
        simp only [f,adj,h.symm y hy x hx]
        by_cases e' : x = y
        · subst y
          simp [(h.zero x hx x hx).mpr rfl]
        · simp [pt, e']
      rw [he]
      simp [pt]
    · have nonzero : g x z ≠ 0 := fun he => e ((h.zero x hx z hz).mp he).symm
      have either : 3 ≤ g x z ∨ g x z = 1 ∨ g x z = 2 := by omega
      rcases either with h3|h1|h2
      · simp [pt,e,far,h3]
      · have t := term hz (f z)
        have ff : 1 ≤ f z z := by simp [f,pt,adj,h1]
        simp only [pt, if_neg e, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
        omega
      · obtain ⟨y,hy,ha,hb⟩ := h.two x hx z hz h2
        have t := term hy (f z)
        have ff : 1 ≤ f z y := by simp [f,adj,ha,hb]
        simp only [pt, if_neg e, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
        omega
  have he : tot n (fun z => tot n (f z)) =
      deg n g x + tot n (fun y => adj g x y * deg n g y) := by
    rw [flip]
    change _ = tot n (adj g x) + _
    rw [← tplus]
    apply teq
    intro y hy
    change tot n (fun z => adj g x y * (pt y z + adj g y z)) = _
    rw [tscale,tplus,point hy,Nat.mul_add,Nat.mul_one]
    rfl
  rw [tplus,tc,tscale,point hx,tplus,he,tplus,tscale,point hx] at hcount
  unfold miss
  omega

theorem deficientPair (h : Input n g) :
    ∃ u, u < n ∧ ∃ v, v < n ∧ g u v = 1 ∧ deg n g u + deg n g v ≤ 6 := by
  have hd := h.deficit
  have hs : ∃ u, u < n ∧ deg n g u < 4 := by
    apply Classical.byContradiction; intro nh
    have hz : tot n (fun x => 4 - deg n g x) = tot n (fun _ => 0) := by
      apply teq
      intro x hx
      have : ¬deg n g x < 4 := fun hl => nh ⟨x,hx,hl⟩
      omega
    rw [tc] at hz
    omega
  obtain ⟨u,hu,hdu⟩ := hs
  refine ⟨u,hu,?_⟩
  by_cases hsmall : deg n g u ≤ 2
  · have hp := h.positive u hu
    have hn : ∃ v, v < n ∧ g u v = 1 := by
      apply Classical.byContradiction; intro nh
      have hz : deg n g u = tot n (fun _ => 0) := by
        unfold deg
        apply teq
        intro x hx
        exact if_neg (fun he => nh ⟨x,hx,he⟩)
      rw [tc] at hz
      omega
    obtain ⟨v,hv,ha⟩ := hn
    exact ⟨v,hv,ha,Nat.add_le_add hsmall (h.cap v hv)⟩
  · have hs' : ∃ v, v < n ∧ deg n g v < 4 ∧ u ≠ v := by
      apply Classical.byContradiction; intro nh
      have hz : tot n (fun x => 4 - deg n g x) = tot n (pt u) := by
        apply teq
        intro x hx
        by_cases e : u = x
        · subst x
          simp [pt]
          omega
        · have : ¬deg n g x < 4 := fun hl => nh ⟨x,hx,hl,e⟩
          simp only [pt, if_neg (Ne.symm e)]
          omega
      rw [point hu] at hz
      omega
    obtain ⟨v,hv,hdv,ne⟩ := hs'
    exact ⟨v,hv,h.clique u hu v hv hdu hdv ne, by omega⟩

theorem nearBound (h : Input n g) {x} (hx : x < n) :
    n ≤ 17 + miss n g x := by
  have hsum : tot n (fun y => adj g x y * deg n g y) ≤
      tot n (fun y => 4 * adj g x y) := by
    apply mono
    intro y hy
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (h.cap y hy)
  rw [tscale] at hsum
  change _ ≤ 4 * deg n g x at hsum
  have := walks h hx
  have := h.cap x hx
  omega

theorem nearPair (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    n + 4 ≤ 1 + miss n g u + 4 * deg n g u + deg n g v := by
  have hsum : tot n (fun y => adj g u y * deg n g y + 4 * pt v y) ≤
      tot n (fun y => 4 * adj g u y + deg n g v * pt v y) := by
    apply mono
    intro y hy
    by_cases e : y = v
    · subst y
      simp [pt,adj,ha,Nat.add_comm]
    · simp only [pt,if_neg e,Nat.mul_zero,Nat.add_zero]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (h.cap y hy)
  rw [tplus,tscale,point hv,tplus,tscale,tscale,point hv] at hsum
  have := walks h hu
  change _ ≤ 4 * deg n g u + _ at hsum
  omega

def marks (u v x : Nat) := pt u x + pt v x

theorem marksum {u v} (hu : u < n) (hv : v < n) (f : Nat → Nat) :
    tot n (fun x => marks u v x * f x) = f u + f v := by
  simp only [marks,Nat.add_mul,tplus,single hu,single hv]

theorem noTie (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) : u ≠ v := by
  intro e
  have := (h.zero u hu v hv).mpr e
  omega

theorem tags {u v x} (hne : u ≠ v) :
    marks u v x = 0 ∨ (marks u v x = 1 ∧ (x = u ∨ x = v)) := by
  unfold marks pt
  split <;> split <;> omega

/-- The far pairs incident to either end of an edge are all distinct.
Count both orientations of these pairs. -/
theorem doubleCount (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    2 * (miss n g u + miss n g v) ≤ tot n (miss n g) := by
  let f : Table := fun x y => marks u v x * far g x y
  have ht : tot n (fun x => tot n (f x)) = miss n g u + miss n g v := by
    unfold f
    simp only [tscale]
    exact marksum hu hv (miss n g)
  have hr : tot n (fun x => tot n (fun y => f y x)) = miss n g u + miss n g v := by
    rw [← flip n n f]
    exact ht
  have hn := noTie h hu hv ha
  rw [Nat.two_mul,← ht]
  have hs : tot n (fun x => tot n (f x)) + tot n (fun x => tot n (fun y => f y x)) ≤
      tot n (miss n g) := by
    rw [← tplus]
    apply mono
    intro x hx
    rw [← tplus]
    unfold miss
    apply mono
    intro y hy
    have z : g x x = 0 := (h.zero x hx x hx).mpr rfl
    have hab : g v u = 1 := (h.symm v hv u hu).trans ha
    unfold f far
    rw [h.symm y hy x hx]
    rcases tags (x:=x) hn with tx|⟨tx,ex⟩ <;>
      rcases tags (x:=y) hn with ty|⟨ty,ey⟩ <;>
      simp only [tx,ty,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.le_refl] <;> try omega
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;>
      split <;> omega
  omega

theorem allCount (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    n*n + (17 + miss n g u) + (17 + miss n g v) ≤
      17*n + tot n (miss n g) + (n + n) := by
  have hn := noTie h hu hv ha
  have hs : tot n (fun x => n + marks u v x * (17 + miss n g x)) ≤
      tot n (fun x => 17 + miss n g x + marks u v x * n) := by
    apply mono
    intro x hx
    have := nearBound h hx
    rcases tags (x:=x) hn with tx|⟨tx,_⟩ <;>
      simp only [tx,Nat.zero_mul,Nat.one_mul,Nat.add_zero] <;> omega
  rw [tplus,tc,marksum hu hv,tplus,marksum hu hv,tplus,tc] at hs
  omega

theorem missBound (h : Input n g) :
    (4*n ≤ tot n (miss n g) + 48) ∧
      (n*n + 10 ≤ 17*n + tot n (miss n g)) := by
  obtain ⟨u,hu,v,hv,ha,ds⟩ := deficientPair h
  have hu' := nearPair h hu hv ha
  have hv' := nearPair h hv hu ((h.symm v hv u hu).trans ha)
  have hf := doubleCount h hu hv ha
  have ha' := allCount h hu hv ha
  omega

def beyond (g : Table) (x y : Nat) : Nat := if 4 ≤ g x y then 1 else 0

theorem counting (h : Input n g) :
    2*(n*n) + tot n (fun x => 4 - deg n g x) + tot n (miss n g) + tot n (fun x => tot n (beyond g x)) ≤
      total n g + 6*n := by
  have hrow : ∀ x, x < n →
      2*n + miss n g x + tot n (beyond g x) ≤
        tot n (g x) + deg n g x + 2 := by
    intro x hx
    have hc : tot n (fun y => 2 + far g x y + beyond g x y) ≤
        tot n (fun y => g x y + adj g x y + 2 * pt x y) := by
      apply mono
      intro y hy
      have := h.zero x hx y hy
      unfold far beyond adj pt
      split <;> split <;> split <;> split <;> omega
    rw [tplus,tplus,tc,tplus,tplus,tscale,point hx,Nat.mul_one] at hc
    exact hc
  have hs := mono hrow
  rw [tplus,tplus,tc,tplus,tplus,tc,Nat.mul_assoc] at hs
  have hd : tot n (deg n g) + tot n (fun x => 4 - deg n g x) = 4*n := by
    rw [← tplus, ← tc n 4]
    apply teq
    intro x hx
    exact Nat.add_sub_of_le (h.cap x hx)
  have hf := h.deficit
  unfold total
  omega

/-- Summed radius-two walk counts are the sum of squared degrees.
A deficit of two forces every degree to be at least two, so its cost
in this sum is at least six per unit. A deficit of four already costs
at least five per unit as every degree is positive. -/
theorem radiusTwo (h : Input n g) :
    n*n + 4*tot n (fun x => 4 - deg n g x) + 4 ≤ 17*n + tot n (miss n g) := by
  let cost := fun x => deg n g x * deg n g x
  let deficit := fun x => 4 - deg n g x
  have hd : tot n deficit = 2 ∨ tot n deficit = 4 := h.deficit
  have hs : tot n cost + 4*tot n deficit + 4 ≤ 16*n := by
    rcases hd with h2|h4
    · have hq : tot n (fun x => cost x + 6 * deficit x) ≤ tot n (fun _ => 16) := by
        apply mono
        intro x hx
        have hp := term hx deficit
        rw [h2] at hp
        have hu := h.cap x hx
        unfold cost deficit at *
        have : deg n g x = 2 ∨ deg n g x = 3 ∨ deg n g x = 4 := by omega
        rcases this with e|e|e <;> rw [e]
        decide
      rw [tplus,tscale,h2,tc] at hq
      omega
    · have hq : tot n (fun x => cost x + 5 * deficit x) ≤ tot n (fun _ => 16) := by
        apply mono
        intro x hx
        have hl := h.positive x hx
        have hu := h.cap x hx
        unfold cost deficit
        have : deg n g x = 1 ∨ deg n g x = 2 ∨ deg n g x = 3 ∨ deg n g x = 4 := by omega
        rcases this with e|e|e|e <;> rw [e] <;> decide
      rw [tplus,tscale,h4,tc] at hq
      omega
  have hx : tot n (fun x => n) ≤
      tot n (fun x => 1 + miss n g x + tot n (fun y => adj g x y * deg n g y)) :=
    mono (fun x hx => walks h hx)
  have he : tot n (fun x => tot n (fun y => adj g x y * deg n g y)) = tot n cost := by
    rw [flip n n (fun x y => adj g x y * deg n g y)]
    apply teq
    intro y hy
    change _ = deg n g y * tot n (adj g y)
    rw [← tscale]
    apply teq
    intro x hx'
    unfold adj
    rw [h.symm x hx' y hy,Nat.mul_comm]
  rw [tc,tplus,he,tplus,tc] at hx
  unfold deficit at hs
  omega

end Low

open Low in
theorem lowerSharp {n : Nat} {g : Table} (hn : 18 ≤ n) (h : Input n g) :
    bnd n + 4 + 5*(tot n (fun x => 4 - deg n g x) - 2) + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) ≤ total n g := by
  have hc := counting h
  unfold beyond at hc
  have hf := radiusTwo h
  have := h.deficit
  have hmul : 18*n ≤ n*n := Nat.mul_le_mul_right n hn
  unfold bnd
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

theorem lowerPlus {n : Nat} {g : Table} (hn : 18 ≤ n) (h : Input n g) :
    bnd n + 4 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) ≤ total n g := by
  have := lowerSharp hn h
  omega

open Low in
theorem lower {n : Nat} {g : Table} (hn : 5 ≤ n) (h : Input n g) :
    bnd n ≤ total n g := by
  by_cases hl : 18 ≤ n
  · have := lowerPlus hl h
    omega
  have hc := counting h
  have hf := (missBound h).1
  have := h.deficit
  have hmul : 5*n ≤ n*n := Nat.mul_le_mul_right n hn
  unfold bnd
  split
  · omega
  split
  · rename_i e
    subst n
    omega
  · have e : n = 17 := by omega
    subst n
    rw [if_pos rfl]
    omega

end Carbon

-- Third

namespace Carbon.Third
open Carbon.Low

variable {n : Nat} {g : Table}

def atTwo (g : Table) (x z : Nat) := if g x z = 2 then 1 else 0
def atThree (g : Table) (x y : Nat) := if g x y = 3 then 1 else 0
def far4 (g : Table) (x y : Nat) := if 4 ≤ g x y then 1 else 0
def miss4 (n : Nat) (g : Table) (x : Nat) := tot n (far4 g x)

/-- Every vertex at distance two has a predecessor, leaving at most
three incident edges that can lead to the next shell. -/
theorem children (h : Input n g) {x z} (hx : x < n) (hz : z < n)
    (h2 : g x z = 2) :
    tot n (fun y => adj g z y * atThree g x y) ≤ 3 := by
  obtain ⟨w,hw,e,f⟩ := h.two x hx z hz h2
  have hs : tot n (fun y => adj g z y * atThree g x y + pt w y) ≤ deg n g z := by
    change _ ≤ tot n (adj g z)
    apply mono
    intro y hy
    by_cases E : y = w
    · subst y
      simp [adj,pt,atThree,e,h.symm z hz w hw,f]
    · simp only [pt,if_neg E,Nat.add_zero]
      unfold atThree
      split <;> simp
  rw [tplus,point hw] at hs
  have := h.cap z hz
  omega

theorem thirdCount (h : Input n g) {x} (hx : x < n) :
    tot n (atThree g x) ≤ 3 * tot n (atTwo g x) := by
  let f : Table := fun z y => atTwo g x z * (adj g z y * atThree g x y)
  have hs : tot n (atThree g x) ≤ tot n (fun y => tot n (fun z => f z y)) := by
    apply mono
    intro y hy
    by_cases E : g x y = 3
    · obtain ⟨z,hz,e,d⟩ := h.three y hy x hx ((h.symm y hy x hx).trans E)
      apply Nat.le_trans _ (term hz (fun z => f z y))
      simp [f,atTwo,atThree,adj,E,h.symm z hz y hy,h.symm x hx z hz,e,d]
    · simp [atThree,E]
  rw [← flip n n f] at hs
  apply Nat.le_trans hs
  rw [← tscale]
  apply mono
  intro z hz
  change tot n (fun y => atTwo g x z * (adj g z y * atThree g x y)) ≤ _
  rw [tscale]
  by_cases E : g x z = 2
  · simpa [atTwo,E] using children h hx hz E
  · simp [atTwo,E]

theorem shells (h : Input n g) {u} (hu : u < n) :
    n = 1 + deg n g u + tot n (atTwo g u) + miss n g u ∧
    miss n g u ≤ 3 * tot n (atTwo g u) + miss4 n g u := by
  have hpart : tot n (fun y => pt u y + adj g u y + atTwo g u y + far g u y) =
      tot n (fun _ => 1) := by
    apply teq
    intro y hy
    have H := h.zero u hu y hy
    unfold pt adj atTwo far
    split <;> split <;> split <;> split <;> omega
  rw [tplus,tplus,tplus,point hu,tc] at hpart
  change 1 + deg n g u + tot n (atTwo g u) + miss n g u = 1*n at hpart
  have hsplit : miss n g u = tot n (atThree g u) + miss4 n g u := by
    unfold miss miss4
    rw [← tplus]
    apply teq
    intro y hy
    unfold far atThree far4
    split <;> split <;> split <;> omega
  have hth := thirdCount h hu
  omega

/-- Bound the ball of radius three about u using the degree of u
and of one of its neighbors v. -/
theorem ball (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    n + 15 ≤ miss4 n g u + 13 * deg n g u + 4 * deg n g v := by
  have hs := shells h hu
  have hnear := nearPair h hu hv ha
  omega

theorem doubleCount4 (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    2 * (miss4 n g u + miss4 n g v) ≤ tot n (miss4 n g) := by
  let f : Table := fun x y => marks u v x * far4 g x y
  have ht : tot n (fun x => tot n (f x)) = miss4 n g u + miss4 n g v := by
    unfold f
    simp only [tscale]
    exact marksum hu hv (miss4 n g)
  have hr : tot n (fun x => tot n (fun y => f y x)) = miss4 n g u + miss4 n g v := by
    rw [← flip n n f]
    exact ht
  have hn := noTie h hu hv ha
  rw [Nat.two_mul,← ht]
  have hs : tot n (fun x => tot n (f x)) + tot n (fun x => tot n (fun y => f y x)) ≤
      tot n (miss4 n g) := by
    rw [← tplus]
    apply mono
    intro x hx
    rw [← tplus]
    unfold miss4
    apply mono
    intro y hy
    have z : g x x = 0 := (h.zero x hx x hx).mpr rfl
    have hab : g v u = 1 := (h.symm v hv u hu).trans ha
    unfold f far4
    rw [h.symm y hy x hx]
    rcases tags (x:=x) hn with tx|⟨tx,ex⟩ <;>
      rcases tags (x:=y) hn with ty|⟨ty,ey⟩ <;>
      simp only [tx,ty,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.le_refl] <;> try omega
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;>
      split <;> omega
  omega

theorem lower (h : Input n g) (u v : Nat) (hu : u < n) (hv : v < n)
    (ha : g u v = 1) (hd : deg n g u + deg n g v ≤ 6) :
    4*n ≤ 144 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) := by
  have hx := ball h hu hv ha
  have hy := ball h hv hu ((h.symm v hv u hu).trans ha)
  have hsum := doubleCount4 h hu hv ha
  change 4*n ≤ 144 + tot n (miss4 n g)
  omega


def lowMark (n : Nat) (g : Table) (x : Nat) :=
  if deg n g x < 4 then 1 else 0

/-- At a deficient vertex x, the other deficits are all in the first shell.
Thus when the total deficit is four, the third ball misses at least
n - 37 + 9 (4 - degree x) vertices for n ≥ 37. -/
theorem atDef (h : Input n g) (hn : 37 ≤ n)
    (hd : tot n (fun x => 4 - deg n g x) = 4) (x : Nat) (hx : x < n) :
    (n-37) * lowMark n g x + 9 * (4-deg n g x) ≤
      lowMark n g x * miss4 n g x := by
  by_cases fx : deg n g x < 4
  · have ht : tot n (fun y => adj g x y * deg n g y + (4 - deg n g y)) ≤
        tot n (fun y => 4 * adj g x y + (4 - deg n g x) * pt x y) := by
      apply mono
      intro y hy
      by_cases e : x = y
      · subst y
        simp [adj,pt,(h.zero x hx x hx).mpr rfl]
      · have hcap := h.cap y hy
        by_cases fy : deg n g y < 4
        · simp [adj,h.clique x hx y hy fx fy e,pt,Ne.symm e]
          omega
        · simp [adj,pt,Ne.symm e,show deg n g y = 4 by omega]
    rw [tplus,hd,tplus,tscale,tscale,point hx] at ht
    change _ + 4 ≤ 4 * deg n g x + (4 - deg n g x) * 1 at ht
    have hw := walks h hx
    have hs := shells h hx
    simp only [lowMark,if_pos fx,Nat.one_mul,Nat.mul_one]
    omega
  · simp [lowMark,fx,show 4 - deg n g x = 0 by omega]

/-- When the total deficit is four, at least two vertices are deficient.
Their far pairs can be counted twice since no two of them are far apart. -/
theorem lowerH2 (h : Input n g) (hn : 37 ≤ n)
    (hd : tot n (fun x => 4 - deg n g x) = 4) :
    4*n ≤ 76 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) := by
  have hk : tot n (fun x => 4 - deg n g x) ≤ tot n (fun x => 3 * lowMark n g x) := by
    apply mono
    intro x hx
    have := h.positive x hx
    unfold lowMark
    split <;> omega
  rw [hd,tscale] at hk
  have hk' := Nat.mul_le_mul_left (n-37) (show 2 ≤ tot n (lowMark n g) by omega)
  have hr := mono (atDef h hn hd)
  rw [tplus,tscale,tscale,hd] at hr
  let f : Table := fun x y => lowMark n g x * far4 g x y
  have ht : tot n (fun x => tot n (f x)) =
      tot n (fun x => lowMark n g x * miss4 n g x) := by
    simp only [f,miss4,tscale]
  have hs : tot n (fun x => tot n (f x)) + tot n (fun x => tot n (fun y => f y x)) ≤
      tot n (miss4 n g) := by
    rw [← tplus]
    apply mono
    intro x hx
    rw [← tplus]
    unfold miss4
    apply mono
    intro y hy
    unfold f far4 lowMark
    rw [h.symm y hy x hx]
    by_cases d : 4 ≤ g x y
    · have e : x ≠ y := fun he => by have := (h.zero x hx y hy).mpr he; omega
      have := h.clique x hx y hy
      simp only [if_pos d,Nat.mul_one]
      split <;> split <;> omega
    · simp [d]
  rw [← flip n n f,ht] at hs
  change 4*n ≤ 76 + tot n (miss4 n g)
  omega

end Carbon.Third

-- Plus

namespace Carbon.Plus
open Carbon.Low Carbon.Third Classical
variable {n : Nat} {g : Table}

private def gap (n : Nat) (g : Table) (x : Nat) := 4 - deg n g x
private def rim (n : Nat) (g : Table) (x : Nat) :=
  tot n (fun y => adj g x y * gap n g y)
private def nextRim (n : Nat) (g : Table) (x : Nat) :=
  tot n (fun y => atTwo g x y * gap n g y)
private def Vic (n : Nat) (g : Table) (x : Nat) :=
  ∃ y, y < n ∧ deg n g y < 4 ∧ g x y ≤ 1
private noncomputable def mark (n : Nat) (g : Table) (x : Nat) := if Vic n g x then 1 else 0

private theorem nearby (h : Input n g) {x y} (hx : x < n) (hy : y < n)
    (hv : Vic n g x) (hdy : deg n g y < 4) : g x y ≤ 2 := by
  obtain ⟨z,hz,hz',e⟩ := hv
  by_cases ex : x = z
  · subst z
    by_cases ey : x = y
    · have := (h.zero x hx y hy).mpr ey
      omega
    · exact Nat.le_trans (Nat.le_of_eq (h.clique x hx y hy hz' hdy ey)) (by decide)
  · by_cases ey : z = y
    · subst z; omega
    have : g x z ≠ 0 := fun hzero => ex ((h.zero x hx z hz).mp hzero)
    exact h.tri x hx z hz y hy (by omega) (h.clique z hz y hy hz' hdy ey)

/-- The third shell loses one possible child for every unfilled bond in the second shell. -/
private theorem tighter (h : Input n g) {x} (hx : x < n) :
    tot n (atThree g x) + nextRim n g x ≤ 3 * tot n (atTwo g x) := by
  let f : Table := fun z y => atTwo g x z * (adj g z y * atThree g x y)
  have hs : tot n (atThree g x) ≤ tot n (fun y => tot n (fun z => f z y)) := by
    apply mono
    intro y hy
    by_cases E : g x y = 3
    · obtain ⟨z,hz,e,d⟩ := h.three y hy x hx ((h.symm y hy x hx).trans E)
      apply Nat.le_trans _ (term hz (fun z => f z y))
      simp [f,atTwo,atThree,adj,E,h.symm z hz y hy,h.symm x hx z hz,e,d]
    · simp [atThree,E]
  rw [← flip n n f] at hs
  apply Nat.le_trans (Nat.add_le_add_right hs _)
  unfold nextRim
  rw [← tplus,← tscale]
  apply mono
  intro z hz
  change tot n (fun y => atTwo g x z * (adj g z y * atThree g x y)) + _ ≤ _
  rw [tscale]
  by_cases E : g x z = 2
  · obtain ⟨w,hw,e,f⟩ := h.two x hx z hz E
    have hb : tot n (fun y => adj g z y * atThree g x y + pt w y) ≤ deg n g z := by
      change _ ≤ tot n (adj g z)
      apply mono
      intro y hy
      by_cases ey : y = w
      · subst y
        simp [adj,pt,atThree,e,h.symm z hz w hw,f]
      · simp only [pt,if_neg ey,Nat.add_zero]
        unfold atThree
        split <;> simp
    rw [tplus,point hw] at hb
    have := h.cap z hz
    simp only [atTwo,if_pos E,Nat.one_mul,Nat.mul_one,gap]
    omega
  · simp [atTwo,E]

private theorem bound (h : Input n g) (hn : 49 ≤ n)
    (hd : tot n (gap n g) = 4) (x : Nat) (hx : x < n) :
    (n-49) * mark n g x + 12 * gap n g x + 3 * rim n g x ≤
      mark n g x * miss4 n g x := by
  by_cases hv : Vic n g x
  · have hh : tot n (fun y => pt x y * gap n g y + adj g x y * gap n g y +
        atTwo g x y * gap n g y) = tot n (gap n g) := by
      apply teq
      intro y hy
      by_cases dy : deg n g y < 4
      · have := nearby h hx hy hv dy
        have := h.zero x hx y hy
        unfold pt adj atTwo
        split <;> split <;> split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
      · simp [gap,show 4 - deg n g y = 0 by omega]
    rw [tplus,tplus,single hx,hd] at hh
    change gap n g x + rim n g x + nextRim n g x = 4 at hh
    have ht : tot n (fun y => adj g x y * deg n g y) + rim n g x = 4 * deg n g x := by
      unfold rim
      change _ = 4 * tot n (adj g x)
      rw [← tplus,← tscale]
      apply teq
      intro y hy
      unfold gap
      rw [← Nat.mul_add,Nat.add_sub_of_le (h.cap y hy),Nat.mul_comm]
    have hw := walks h hx
    have hp : miss n g x = tot n (atThree g x) + miss4 n g x := by
      unfold miss miss4
      rw [← tplus]
      apply teq
      intro y hy
      unfold far atThree far4
      split <;> split <;> split <;> omega
    have hh' := (shells h hx).1
    have hu := tighter h hx
    have hg : gap n g x + deg n g x = 4 := Nat.sub_add_cancel (h.cap x hx)
    simp only [mark,if_pos hv,Nat.mul_one,Nat.one_mul]
    omega
  · have ht : rim n g x = tot n (fun _ => 0) := by
      apply teq
      intro y hy
      by_cases dy : deg n g y < 4
      · have : g x y ≠ 1 := fun e => hv ⟨y,hy,dy,Nat.le_of_eq e⟩
        simp [adj,this]
      · simp [gap,show 4 - deg n g y = 0 by omega]
    have hd' : ¬deg n g x < 4 :=
      fun e => hv ⟨x,hx,e,by rw [(h.zero x hx x hx).mpr rfl]; decide⟩
    simp [mark,hv,ht,tc,gap,show 4 - deg n g x = 0 by omega]

private theorem markedDegree (h : Input n g) {x} (hx : x < n) (hd : deg n g x < 4) :
    1 + deg n g x ≤ tot n (mark n g) := by
  have hs : tot n (fun y => pt x y + adj g x y) ≤ tot n (mark n g) := by
    apply mono
    intro y hy
    have hz := h.zero x hx y hy
    by_cases e : g x y ≤ 1
    · have hv : Vic n g y := ⟨x,hx,hd,by rw [h.symm y hy x hx]; exact e⟩
      simp only [pt,adj,mark,if_pos hv]
      split <;> split <;> omega
    · simp only [pt,adj]
      split <;> split <;> omega
  rw [tplus,point hx] at hs
  exact hs

private theorem double (h : Input n g)
    (tri3 : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
      g x y = 1 → g y z ≤ 2 → g x z ≤ 3) :
    2 * tot n (fun x => mark n g x * miss4 n g x) ≤ tot n (miss4 n g) := by
  let f : Table := fun x y => mark n g x * far4 g x y
  have ht : tot n (fun x => tot n (f x)) =
      tot n (fun x => mark n g x * miss4 n g x) := by
    simp only [f,miss4,tscale]
  have hs : tot n (fun x => tot n (f x)) + tot n (fun x => tot n (fun y => f y x)) ≤
      tot n (miss4 n g) := by
    rw [← tplus]
    apply mono
    intro x hx
    rw [← tplus]
    unfold miss4
    apply mono
    intro y hy
    unfold f far4 mark
    rw [h.symm y hy x hx]
    by_cases d : 4 ≤ g x y
    · have nxy : Vic n g x → ¬ Vic n g y := by
        intro hv hw
        obtain ⟨z,hz,zd,e⟩ := hv
        have t := nearby h hy hz hw zd
        rw [h.symm y hy z hz] at t
        by_cases eq : x = z
        · subst z; omega
        have ne : g x z ≠ 0 := fun e' => eq ((h.zero x hx z hz).mp e')
        have := tri3 x hx z hz y hy (by omega) t
        omega
      simp only [if_pos d,Nat.mul_one]
      split <;> split <;> first | omega | exact False.elim (nxy (by assumption) (by assumption))
    · simp [d]
  rw [← flip n n f,ht] at hs
  omega

theorem strongH2 (h : Input n g) (hn : 49 ≤ n)
    (hd : tot n (fun x => 4 - deg n g x) = 4)
    (tri3 : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
      g x y = 1 → g y z ≤ 2 → g x z ≤ 3) :
    6*n ≤ 162 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) ∧
    (n ≤ 55 → 8*n ≤ 260 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0))) := by
  change tot n (gap n g) = 4 at hd
  have hk : tot n (gap n g) ≤ tot n (fun x => 3 * lowMark n g x) := by
    apply mono
    intro x hx
    have := h.positive x hx
    unfold lowMark gap
    split <;> omega
  rw [hd,tscale] at hk
  have hm : 3 ≤ tot n (mark n g) := by
    apply Classical.byContradiction
    intro hm
    have hs : tot n (fun x => 3 * lowMark n g x) ≤ tot n (gap n g) := by
      apply mono
      intro x hx
      have := h.positive x hx
      unfold lowMark gap
      split
      · have := markedDegree h hx (by assumption)
        omega
      · omega
    rw [tscale,hd] at hs
    omega
  have hb : tot n (rim n g) = tot n (fun x => deg n g x * gap n g x) := by
    unfold rim
    rw [Low.flip]
    apply teq
    intro x hx
    rw [Nat.mul_comm,deg,← tscale]
    apply teq
    intro y hy
    rw [Nat.mul_comm]
    simp only [adj,h.symm y hy x hx]
  have hc : tot n (fun x => 3 * lowMark n g x) ≤ tot n (rim n g) := by
    rw [hb]
    apply mono
    intro x hx
    have := h.positive x hx
    have := h.cap x hx
    unfold lowMark gap
    rcases (show deg n g x = 1 ∨ deg n g x = 2 ∨ deg n g x = 3 ∨ deg n g x = 4 by omega)
      with e|e|e|e <;> simp [e]
  rw [tscale] at hc
  have ht := mono (bound h hn hd)
  rw [tplus,tplus,tscale,tscale,tscale,hd] at ht
  have hp := double h tri3
  have hm' := Nat.mul_le_mul_left (n-49) hm
  change 6*n ≤ 162 + tot n (miss4 n g) ∧ (n ≤ 55 → 8*n ≤ 260 + tot n (miss4 n g))
  by_cases k : 4 ≤ tot n (mark n g)
  · have := Nat.mul_le_mul_left (n-49) k
    constructor
    · omega
    · intro h55; omega
  · have hs : tot n (fun x => 6 * lowMark n g x) ≤
        tot n (fun x => deg n g x * gap n g x + gap n g x) := by
      apply mono
      intro x hx
      have := h.positive x hx
      by_cases e : deg n g x < 4
      · have := markedDegree h hx e
        rcases (show deg n g x = 1 ∨ deg n g x = 2 by omega) with d|d <;>
          simp [d,lowMark,gap]
      · simp [lowMark,e]
    rw [tscale,tplus,hd,← hb] at hs
    constructor
    · omega
    · intro h55; omega

theorem lowerH2 (h : Input n g) (hn : 49 ≤ n)
    (hd : tot n (fun x => 4 - deg n g x) = 4)
    (tri3 : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
      g x y = 1 → g y z ≤ 2 → g x z ≤ 3) :
    6*n ≤ 162 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) := by
  have := (strongH2 h hn hd tri3).1
  omega

end Carbon.Plus

namespace Carbon
open scoped BigOperators

theorem sumFin {n : ℕ} (f : Nat → Nat) : (∑ i : Fin n, f i.val) = tot n f := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [Finset.sum_range_succ, ih, tot]

end Carbon


namespace LowerBridge
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open Carbon Low
open scoped BigOperators
open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Every nontrivial shortest walk has a first edge decreasing the distance by one. -/
theorem firstEdge (hc : G.Connected) {x y : Fin n} (h : x ≠ y) :
    ∃ z, G.dist x z = 1 ∧ G.dist z y + 1 = G.dist x y := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact False.elim (h rfl)
  | @cons _ b _ e p =>
    have he := SimpleGraph.dist_eq_one_iff_adj.mpr e
    have le := SimpleGraph.dist_le p
    have tr := hc.dist_triangle (u := x) (v := b) (w := y)
    rw [SimpleGraph.Walk.length_cons] at hp
    exact ⟨b,he,by omega⟩

theorem transfer (hn : 5 ≤ n) (hc : OMA.S_chemical_graph_minimum_wiener_index_four_regular.Chemical G)
    (cl : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    {k : ℕ} (hk : k = 2 ∨ k = 4) (sum : (∑ i, (4 - G.degree i)) = k) :
    ∃ t : Table, Input n t ∧ tot n (fun i => 4 - deg n t i) = k ∧
      (∀ x, x < n → ∀ y, y < n → ∀ z, z < n → t x z ≤ t x y + t y z) ∧
      total n t / 2 = OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener G := by
  obtain ⟨conn,cap⟩ := hc
  let v : ℕ → Fin n := fun i => if hi : i < n then ⟨i,hi⟩ else ⟨0,by omega⟩
  have val : ∀ i : Fin n, v i.val = i := by
    intro i
    simp [v,i.isLt]
  have iv : ∀ i, i < n → (v i).val = i := by
    intro i hi
    simp [v,hi]
  let t : Table := fun x y => G.dist (v x) (v y)
  have de : ∀ i, deg n t i = G.degree (v i) := by
    intro i
    unfold deg
    rw [← Carbon.sumFin, ← SimpleGraph.card_neighborFinset_eq_degree]
    have feq : G.neighborFinset (v i) =
        Finset.univ.filter (fun j : Fin n => t i j.val = 1) := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, t, val, SimpleGraph.dist_eq_one_iff_adj]
    rw [feq,Finset.card_filter]
  have ds : tot n (fun i => 4 - deg n t i) = k := by
    rw [← Carbon.sumFin]
    refine Eq.trans (Finset.sum_congr rfl ?_) sum
    intro i _
    rw [de, val]
  have tri : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n → t x z ≤ t x y + t y z :=
    fun _ _ _ _ _ _ => conn.dist_triangle
  have zero : ∀ x, x < n → ∀ y, y < n → (t x y = 0 ↔ x = y) := by
    intro x hx y hy
    change G.dist (v x) (v y) = 0 ↔ x = y
    rw [conn.dist_eq_zero_iff, Fin.ext_iff, iv x hx, iv y hy]
  have step : ∀ x, x < n → ∀ y, y < n → x ≠ y →
      ∃ z, z < n ∧ t x z = 1 ∧ t z y + 1 = t x y := by
    intro x hx y hy ne
    have hne : v x ≠ v y := by rw [Ne,Fin.ext_iff,iv x hx,iv y hy]; exact ne
    obtain ⟨z,he,hl⟩ := firstEdge conn hne
    exact ⟨z.val,z.isLt,by simpa only [t,val] using he,by simpa only [t,val] using hl⟩
  refine ⟨t,?_,ds,tri,?_⟩
  · refine ⟨zero,fun _ _ _ _ => SimpleGraph.dist_comm,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x hx y hy h
      have := zero x hx y hy
      obtain ⟨z,hz,e,l⟩ := step x hx y hy (by omega)
      exact ⟨z,hz,e,by omega⟩
    · intro x _
      rw [de]
      exact cap _
    · intro x hx y hy dx dy ne
      rw [de] at dx dy
      apply SimpleGraph.dist_eq_one_iff_adj.mpr
      apply cl _ _ dx dy
      rw [Ne,Fin.ext_iff,iv x hx,iv y hy]
      exact ne
    · rw [ds]
      exact hk
    · intro x hx
      let y := if x = 0 then 1 else 0
      have hy : y < n := by unfold y; split <;> omega
      obtain ⟨z,hz,e,_⟩ := step x hx y hy (by unfold y; split <;> omega)
      have hp := term hz (fun j => if t x j = 1 then 1 else 0)
      rw [if_pos e] at hp
      exact hp
    · intro x hx y hy h
      have := zero x hx y hy
      obtain ⟨z,hz,e,l⟩ := step x hx y hy (by omega)
      exact ⟨z,hz,e,by omega⟩
    · intro x hx y hy z hz e f
      have := tri x hx y hy z hz
      omega
    · intro x hx y hy ne
      obtain ⟨z,hz,e,l⟩ := step x hx y hy ne
      exact ⟨z,hz,e,by omega⟩
  · unfold total OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener
    rw [← Carbon.sumFin]
    simp only [← Carbon.sumFin (n:=n), t, val]

end LowerBridge

namespace Carbon.Splits

def L2 (n : Nat) : Nat :=
  if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
  else if n ≤ 41 then n*(3*n-23)/2 + 5 else n*(3*n-23)/2 + (2*n-65)

def L4 (n : Nat) : Nat :=
  if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
  else if n ≤ 41 then n*(3*n-23)/2 + 5 else if n ≤ 50 then n*(3*n-23)/2 + (2*n-31)
  else if n ≤ 55 then n*(3*n-23)/2 + (4*n-118) else n*(3*n-23)/2 + (3*n-69)

private theorem base_eq (n : Nat) :
    n*(3*n-23) = 3*(n*n) - 23*n := by
  rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc, Nat.mul_comm n 23]

private theorem small {n : Nat} (hn : 5 ≤ n) (hu : n ≤ 41) :
    L2 n = bnd n / 2 ∧ L4 n = bnd n / 2 := by
  have hm : 5*n ≤ n*n := Nat.mul_le_mul_right n hn
  unfold L2 L4 bnd
  rw [base_eq, Nat.mul_sub, Nat.mul_comm n 3]
  by_cases h : n ≤ 15
  · simp only [if_pos h]; omega
  simp only [if_neg h, if_pos hu]
  split <;> first | omega | split <;> omega

private theorem big {n : Nat} (hn : 42 ≤ n) :
    L2 n = (bnd n + 4 + 4*n - 144)/2 ∧
    L4 n = (if n ≤ 50 then (bnd n + 4 + 4*n - 76)/2
      else if n ≤ 55 then (bnd n + 14 + 8*n - 260)/2
      else (bnd n + 14 + 6*n - 162)/2) := by
  unfold L2 L4 bnd
  rw [base_eq]
  simp only [if_neg (show ¬ n ≤ 15 by omega),if_neg (show n ≠ 16 by omega),
    if_neg (show n ≠ 17 by omega), if_neg (show ¬ n ≤ 41 by omega)]
  constructor
  · omega
  · split <;> first | omega | split <;> omega


end Carbon.Splits

open Carbon Carbon.Splits
open OMA.S_chemical_graph_minimum_wiener_index_four_regular

theorem OMA.solution : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1.H1 := by
  intro n hn G hc cl ds
  obtain ⟨d,h,hd,tri,eq⟩ := LowerBridge.transfer hn hc cl (.inr rfl) ds
  change L4 n ≤ _
  rw [← eq]
  by_cases hs : n ≤ 41
  · rw [(Carbon.Splits.small hn hs).2]
    exact Nat.div_le_div_right (lower hn h)
  rw [(Carbon.Splits.big (by omega : 42 ≤ n)).2]
  have lb := lowerSharp (by omega) h
  rw [hd] at lb
  split
  · have := Third.lowerH2 h (by omega) hd
    omega
  · have ht : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
        d x y = 1 → d y z ≤ 2 → d x z ≤ 3 := by
      intro x hx y hy z hz he f
      have := tri x hx y hy z hz
      omega
    have hf := Plus.strongH2 h (by omega) hd ht
    split
    · have := hf.2 (by omega)
      omega
    · have := hf.1
      omega
