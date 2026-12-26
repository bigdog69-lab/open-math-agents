import BoundSteps

/-!
The current thresholds cannot support a strict witness at every order.
Every graph of maximum degree four has at most 4, 12 and 36 vertices
at distances 1, 2 and 3 from any fixed vertex. Charge all distances
as four and subtract the largest possible discount from these shells.
-/
namespace Carbon.Limit
open Low Splits
variable {n : Nat} {A : Edges} {d : Table}

def shell (d : Table) (x k y : Nat) := if d x y = k then 1 else 0

private theorem dsym (G : Chemical n A d) {x y : Nat} (hx : x < n) (hy : y < n) :
    d x y = d y x :=
  Nat.le_antisymm (G.shortest _ hx _ hy _ ((G.path _ hy _ hx).reverse G))
    (G.shortest _ hy _ hx _ ((G.path _ hx _ hy).reverse G))

private theorem nextShell (G : Chemical n A d) {x : Nat} (hx : x < n)
    (k : Nat) (hk : 0 < k) :
    tot n (shell d x (k+1)) ≤ 3 * tot n (shell d x k) := by
  let f : Table := fun z y => shell d x k z * (adj d z y * shell d x (k+1) y)
  have cover : tot n (shell d x (k+1)) ≤ tot n (fun y => tot n (fun z => f z y)) := by
    apply mono
    intro y hy
    by_cases E : d x y = k+1
    · have := G.diagonal hy hx
      have sy := dsym G hy hx
      obtain ⟨z,hz,e,l⟩ := G.step hy hx (by omega)
      have ez : d x z = k := by rw [dsym G hx hz]; omega
      apply Nat.le_trans _ (term hz (fun z => f z y))
      simp [f,shell,adj,E,ez,dsym G hz hy,e]
    · simp [shell,E]
  rw [← flip n n f] at cover
  apply Nat.le_trans cover
  rw [← tscale]
  apply mono
  intro z hz
  change tot n (fun y => shell d x k z * (adj d z y * shell d x (k+1) y)) ≤ _
  rw [tscale]
  by_cases E : d x z = k
  · have := G.diagonal hz hx
    have sy := dsym G hz hx
    obtain ⟨w,hw,e,l⟩ := G.step hz hx (by omega)
    have ew : d x w ≠ k+1 := by rw [dsym G hx hw]; omega
    have hs : tot n (fun y => adj d z y * shell d x (k+1) y + pt w y) ≤ deg n d z := by
      change _ ≤ tot n (adj d z)
      apply mono
      intro y hy
      by_cases eq : y = w
      · subst y
        simp [adj,pt,shell,e,ew]
      · simp only [pt,if_neg eq,Nat.add_zero]
        unfold shell
        split <;> simp
    rw [tplus,point hw,G.deg_eq hz] at hs
    have cap := G.cap z hz
    have hh : tot n (fun y => adj d z y * shell d x (k+1) y) ≤ 3 := by omega
    simpa only [show shell d x k z = 1 by simp [shell,E], Nat.one_mul,Nat.mul_one] using hh
  · simp [shell,E]

theorem radiusThree (G : Chemical n A d) : 4*(n*n) ≤ total n d + 76*n := by
  have rows : tot n (fun _ => 4*n) ≤ tot n (fun x => tot n (d x) + 76) := by
    apply mono
    intro x hx
    have h1 : tot n (shell d x 1) ≤ 4 := by
      change deg n d x ≤ 4
      rw [G.deg_eq hx]
      exact G.cap x hx
    have h2 := nextShell G hx 1 (by decide)
    have h3 := nextShell G hx 2 (by decide)
    change tot n (shell d x 2) ≤ 3 * tot n (shell d x 1) at h2
    change tot n (shell d x 3) ≤ 3 * tot n (shell d x 2) at h3
    have r : tot n (fun _ => 4) ≤ tot n (fun y =>
        d x y + 4*pt x y + 3*shell d x 1 y + 2*shell d x 2 y + shell d x 3 y) := by
      apply mono
      intro y hy
      have := G.diagonal hx hy
      unfold pt shell
      split <;> split <;> split <;> split <;> omega
    simp only [tc,tplus,tscale,point hx] at r
    omega
  rw [tc,tplus,tc,Nat.mul_assoc] at rows
  exact rows

theorem limits (G : Chemical n A d) :
    (55 ≤ n → L2 n ≤ wiener n d) ∧ (57 ≤ n → L4 n ≤ wiener n d) := by
  have r := radiusThree G
  have e : n*(3*n-23) = 3*(n*n) - 23*n := by
    rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc, Nat.mul_comm n 23]
  unfold L2 L4 wiener
  constructor
  · intro hn
    simp only [if_neg (show ¬ n ≤ 15 by omega), if_neg (show n ≠ 16 by omega),
        if_neg (show n ≠ 17 by omega), if_neg (show ¬ n ≤ 41 by omega), e]
    have h : 57*n ≤ n*n + 130 := by
      by_cases a : 57 ≤ n
      · have := Nat.mul_le_mul_right n a; omega
      · have := Nat.mul_le_mul_right n hn; omega
    omega
  · intro hn
    simp only [if_neg (show ¬ n ≤ 15 by omega), if_neg (show n ≠ 16 by omega),
        if_neg (show n ≠ 17 by omega), if_neg (show ¬ n ≤ 41 by omega),
        if_neg (show ¬ n ≤ 50 by omega), if_neg (show ¬ n ≤ 55 by omega), e]
    have h : 59*n ≤ n*n + 138 := by
      by_cases a : 59 ≤ n
      · have := Nat.mul_le_mul_right n a; omega
      · have := Nat.mul_le_mul_right n hn; omega
    omega

end Carbon.Limit

#print axioms Carbon.Limit.radiusThree
#print axioms Carbon.Limit.limits
