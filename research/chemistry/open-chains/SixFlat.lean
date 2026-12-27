import CaseFar
import CaseNear
import CaseBoth0
import CaseBoth1

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026
-- Source: https://lefttosolve.com/chemistry/p/fixed-angle-chain-flat-state-connected
-- Part of the companion Lean proof. See README.md for verification instructions.

/-!
# All simple flat states of a six-edge chain are connected
The hypotheses allow arbitrary positive edge lengths and arbitrary bond angles
in (0,π]. The target is the original project predicate on six-edge chains.
See ChainLift.Plane.six_flat at the end of this file.
-/

/- FatalFar -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {O T U E V W H G L J K P I Q A B : E3} {R D : E3 → E3}

theorem fatal_far (s : Scene O U E T V W H R D I K)
    (t : Scene O (R U) (R E) T V W G R D J Q) : False := by
  have rq := s.near
  have n := t.front.image
  rw [rq.inv,rq.inv] at n
  have a := s.fig
  have b := t.fig
  have eq := s.front.unique t.front.plane t.front.inline n a.sO a.sT a.sU a.sE
  subst J
  have x := t.front.first
  have y := t.front.last
  rw [rq.inv] at x y
  have nz := s.front.nz a.sO a.sT
  exact CaseFar.impossible {
    O := O, T := I, U := U, u := R U, E := E, e := R E, W := W, H := H, h := G
    cOTU := nz
    vUTE := s.front.src
    vuTe := s.front.image
    flipO := R
    rOT := rq.rev
    eqOTO := rq.left a.sO
    eqOTT := s.front.fix
    eqOTU := rfl
    eqOTu := rq.inv U
    eqOTE := rfl
    eqOTe := rq.inv E
    dOUWH := a.aOUWH nz
    dUEWH := a.aUEWH nz
    dOuWh := b.aOUWH nz
    dueWh := b.aUEWH nz
    m9 := both_tip s.front.first b s.front.image
    m10 := hits_tip s.front.last b s.front.image
    m11 := both_tip x a s.front.src
    m12 := hits_tip y a s.front.src
  }

end Plane

end
end ChainLift

/- FatalNear -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
noncomputable section
namespace Plane

variable {O T U E V W H G L J K P I Q A B : E3} {R D : E3 → E3}

theorem fatal_near (s : Scene O U E T V W H R D I K)
    (t : Scene O (R U) G T V W H R D J Q)
    (x : Order I O T J) : False := by
  have r := s.near
  have n := s.front.nc
  have j := t.front.image
  have m := t.front.first
  rw [r.inv] at j m
  exact CaseNear.impossible {
    O := O
    T := T
    U := U
    u := R U
    E := E
    e := R E
    F := R G
    f := G
    L := I
    J := J
    V := V
    W := W
    H := H
    cOTU := n
    vLOT := x.first
    vLOJ := x.left
    vLTJ := x.right
    vOTJ := x.last
    vULE := s.front.src
    vUJF := j
    vuLe := s.front.image
    vuJf := t.front.src
    flipL := R
    rLOTJ := r.rev
    eqLOTJL := s.front.fix
    eqLOTJO := r.left s.fig.sO
    eqLOTJT := r.right s.fig.sT
    eqLOTJJ := t.front.fix
    eqLOTJU := rfl
    eqLOTJu := r.inv U
    eqLOTJE := rfl
    eqLOTJe := r.inv E
    eqLOTJF := r.inv G
    eqLOTJf := rfl
    dOTVW := t.fig.aOTVW n
    dOTWH := t.fig.aOTWH n
    dTVWH := separate n t.fig.sT t.fig.sV t.fig.sW t.fig.sH t.fig.nTV t.fig.nWH (fun v => t.fig.dWHTV (meet.symm v))
    dOUTV := separate n s.fig.sO s.fig.sU s.fig.sT s.fig.sV s.fig.nOU s.fig.nTV (fun v => s.fig.dTVOU (meet.symm v))
    dOUVW := s.fig.aOUVW n
    dOUWH := s.fig.aOUWH n
    dUETV := separate n s.fig.sU s.fig.sE s.fig.sT s.fig.sV s.fig.nUE s.fig.nTV (fun v => s.fig.dTVUE (meet.symm v))
    dUEVW := s.fig.aUEVW n
    dUEWH := s.fig.aUEWH n
    dOuTV := separate n t.fig.sO t.fig.sU t.fig.sT t.fig.sV t.fig.nOU t.fig.nTV (fun v => t.fig.dTVOU (meet.symm v))
    dOuVW := t.fig.aOUVW n
    dOuWH := t.fig.aOUWH n
    dufTV := separate n t.fig.sU t.fig.sE t.fig.sT t.fig.sV t.fig.nUE t.fig.nTV (fun v => t.fig.dTVUE (meet.symm v))
    dufVW := t.fig.aUEVW n
    dufWH := t.fig.aUEWH n
    m23 := both.drop s.front.first t.fig
    m24 := s.front.last
    m25 := both.drop m s.fig
    m26 := t.front.last
  }

end Plane
end
end ChainLift

/- FatalBoth0 -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
noncomputable section
namespace Plane

variable {O T U E V W H G L J K P I Q A B : E3} {R D : E3 → E3}

theorem fatal_both0 (s : Scene O U E T V W H R D I K)
    (t : Scene O (R U) G T V W A R D J Q)
    (x : Order I O T J) (y : Order K V T Q) : False := by
  have r := s.near
  have n := s.front.nc
  have j := t.front.image
  have m := t.front.first
  rw [r.inv] at j m
  exact CaseBoth0.impossible {
    O := O
    T := T
    U := U
    u := R U
    E := E
    e := R E
    F := R G
    f := G
    L := I
    J := J
    V := V
    W := W
    w := D W
    A := H
    a := D H
    B := A
    b := D A
    Q := K
    P := Q
    cOTU := n
    vLOT := x.first
    vLOJ := x.left
    vLTJ := x.right
    vOTJ := x.last
    vULE := s.front.src
    vUJF := j
    vuLe := s.front.image
    vuJf := t.front.src
    flipL := R
    rLOTJ := r.rev
    eqLOTJL := s.front.fix
    eqLOTJO := r.left s.fig.sO
    eqLOTJT := r.right s.fig.sT
    eqLOTJJ := t.front.fix
    eqLOTJU := rfl
    eqLOTJu := r.inv U
    eqLOTJE := rfl
    eqLOTJe := r.inv E
    eqLOTJF := r.inv G
    eqLOTJf := rfl
    cVTW := s.back.nc
    vQVT := y.first
    vQVP := y.left
    vQTP := y.right
    vVTP := y.last
    vWQA := s.back.src
    vWPB := t.back.src
    vwQa := s.back.image
    vwPb := t.back.image
    flipQ := D
    rQVTP := s.far.rev
    eqQVTPQ := s.back.fix
    eqQVTPV := s.far.left s.fig.sV
    eqQVTPT := s.far.right s.fig.sT
    eqQVTPP := t.back.fix
    eqQVTPW := rfl
    eqQVTPw := s.far.inv W
    eqQVTPA := rfl
    eqQVTPa := s.far.inv H
    eqQVTPB := rfl
    eqQVTPb := s.far.inv A
    dOTVW := t.fig.aOTVW n
    dOTWA := s.fig.aOTWH n
    dOTWB := t.fig.aOTWH n
    dTVOU := s.fig.aTVOU n
    dTVUE := s.fig.aTVUE n
    dTVOu := t.fig.aTVOU n
    dTVuf := t.fig.aTVUE n
    dUEOT := s.fig.aUEOT n
    dufOT := t.fig.aUEOT n
    dWATV := s.fig.aWHTV n
    dWBTV := t.fig.aWHTV n
    dOUVW := s.fig.aOUVW n
    dOUWA := s.fig.aOUWH n
    dUEVW := s.fig.aUEVW n
    dUEWA := s.fig.aUEWH n
    dOuVW := t.fig.aOUVW n
    dOuWB := t.fig.aOUWH n
    dufVW := t.fig.aUEVW n
    dufWB := t.fig.aUEWH n
    m34 := s.front.first
    m35 := s.front.last
    m36 := m
    m37 := t.front.last
    m38 := by simpa only [both,meet,segment_symm (𝕜:=ℝ) T O] using s.back.first
    m39 := by simpa only [hits,meet,segment_symm (𝕜:=ℝ) T O] using s.back.last
    m40 := by simpa only [both,meet,segment_symm (𝕜:=ℝ) T O] using t.back.first
    m41 := by simpa only [hits,meet,segment_symm (𝕜:=ℝ) T O] using t.back.last
  }

end Plane
end
end ChainLift

/- FatalBoth1 -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
noncomputable section
namespace Plane

variable {O T U E V W H G L J K P I Q A B : E3} {R D : E3 → E3}

theorem fatal_both1 (s : Scene O U E T V W H R D I K)
    (t : Scene O (R U) G T V W A R D J Q)
    (x : Order I O T J) (y : Order Q V T K) : False := by
  have r := s.near
  have n := s.front.nc
  have j := t.front.image
  have m := t.front.first
  rw [r.inv] at j m
  exact CaseBoth1.impossible {
    O := O
    T := T
    U := U
    u := R U
    E := E
    e := R E
    F := R G
    f := G
    L := I
    J := J
    V := V
    W := W
    w := D W
    A := A
    a := D A
    B := H
    b := D H
    Q := Q
    P := K
    cOTU := n
    vLOT := x.first
    vLOJ := x.left
    vLTJ := x.right
    vOTJ := x.last
    vULE := s.front.src
    vUJF := j
    vuLe := s.front.image
    vuJf := t.front.src
    flipL := R
    rLOTJ := r.rev
    eqLOTJL := s.front.fix
    eqLOTJO := r.left s.fig.sO
    eqLOTJT := r.right s.fig.sT
    eqLOTJJ := t.front.fix
    eqLOTJU := rfl
    eqLOTJu := r.inv U
    eqLOTJE := rfl
    eqLOTJe := r.inv E
    eqLOTJF := r.inv G
    eqLOTJf := rfl
    cVTW := s.back.nc
    vQVT := y.first
    vQVP := y.left
    vQTP := y.right
    vVTP := y.last
    vWQA := t.back.src
    vWPB := s.back.src
    vwQa := t.back.image
    vwPb := s.back.image
    flipQ := D
    rQVTP := s.far.rev
    eqQVTPQ := t.back.fix
    eqQVTPV := s.far.left s.fig.sV
    eqQVTPT := s.far.right s.fig.sT
    eqQVTPP := s.back.fix
    eqQVTPW := rfl
    eqQVTPw := s.far.inv W
    eqQVTPA := rfl
    eqQVTPa := s.far.inv A
    eqQVTPB := rfl
    eqQVTPb := s.far.inv H
    dOTVW := t.fig.aOTVW n
    dOTWA := t.fig.aOTWH n
    dOTWB := s.fig.aOTWH n
    dTVOU := s.fig.aTVOU n
    dTVUE := s.fig.aTVUE n
    dTVOu := t.fig.aTVOU n
    dTVuf := t.fig.aTVUE n
    dUEOT := s.fig.aUEOT n
    dufOT := t.fig.aUEOT n
    dWATV := t.fig.aWHTV n
    dWBTV := s.fig.aWHTV n
    dOUVW := s.fig.aOUVW n
    dOUWB := s.fig.aOUWH n
    dUEVW := s.fig.aUEVW n
    dUEWB := s.fig.aUEWH n
    dOuVW := t.fig.aOUVW n
    dOuWA := t.fig.aOUWH n
    dufVW := t.fig.aUEVW n
    dufWA := t.fig.aUEWH n
    m34 := s.front.first
    m35 := s.front.last
    m36 := m
    m37 := t.front.last
    m38 := by simpa only [both,meet,segment_symm (𝕜:=ℝ) T O] using s.back.first
    m39 := by simpa only [hits,meet,segment_symm (𝕜:=ℝ) T O] using s.back.last
    m40 := by simpa only [both,meet,segment_symm (𝕜:=ℝ) T O] using t.back.first
    m41 := by simpa only [hits,meet,segment_symm (𝕜:=ℝ) T O] using t.back.last
  }

end Plane
end
end ChainLift

/- PlaneImpossible -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {O T U E V W H G L J K P I Q A B : E3} {R D : E3 → E3}

lemma sorted_bad (s : Scene O U E T V W H R D I K)
    (t : Scene O (R U) G T V W A R D J Q)
    (x : Order I O T J) (right : A = H ∨ ar V W A = -ar V W H) : False := by
  rcases right with rfl|q
  · exact fatal_near s t x
  rcases s.back.same t.back s.fig.sV s.fig.sT q with z|z
  · exact fatal_both0 s t x z
  exact fatal_both1 s t x z

/-- Two aligned figures in opposite classes cannot have both pivots blocked
in both figures. The terminal conditions allow the choice on either end. -/
theorem no_pair (s : Scene O U E T V W H R D I K)
    (t : Scene O (R U) G T V W A R D J Q)
    (left : G = R E ∨ ar O (R U) G = ar O U E)
    (right : A = H ∨ ar V W A = -ar V W H) : False := by
  rcases left with rfl|q
  · exact fatal_far s t
  rcases Mark.opposite s.near s.front t.front s.fig.sO s.fig.sT q with x|x
  · exact sorted_bad s t x right
  have u : Scene O (R (R U)) E T V W H R D I K := by rw [s.near.inv];exact s
  refine sorted_bad t u x ?_
  rcases right with e|e
  · exact Or.inl e.symm
  exact Or.inr (by rw [e, neg_neg])

end Plane

end
end ChainLift

/- PlaneRay -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Plane

variable {a b c d e f g h z : E3} {r s t u : ℝ}


def ray (o : E3) (z : ℂ) (p : E3) := sweep (unitVec 0 z) 1 1 (p-o) + o
def vec (l : ℝ) (z : ℂ) := l • unitVec 0 z

lemma vec_sky (r : ℝ) (z : ℂ) : sky (vec r z) := by
  simp [sky,vec,unitVec]

lemma sky_zero : sky (0 : E3) := by simp [sky]
lemma sky.add (x : sky a) (y : sky b) : sky (a+b) := by
  unfold sky at *
  rw [PiLp.add_apply,x,y,add_zero]
lemma sky.neg (x : sky a) : sky (-a) := by unfold sky at *;simp [x]

lemma ray_start (a : E3) (z : ℂ) : ray a z a = a := by simp [ray]

lemma ar_shift (a b c d : E3) : ar (a+d) (b+d) (c+d) = ar a b c := by
  simp only [ar,PiLp.add_apply]
  ring

lemma ray_reverses (a : E3) {z : ℂ} (hz : Complex.normSq z = 1) :
    reverses (ray a z) := by
  intro b c d
  unfold ray
  rw [ar_shift]
  have u : horizontal 0 = 1 := by simp [horizontal]
  simp only [sweep_half,dot_xyz,ar,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  rw [Complex.normSq_apply] at hz
  let X := (unitVec 0 z)
  have h : X 0 = z.re := by change horizontal 0 * z.re = z.re;rw [u,one_mul]
  have k : X 1 = z.im := by change horizontal 0 * z.im = z.im;rw [u,one_mul]
  have t : X 2 = 0 := rfl
  unfold X at h k t
  rw [h,k,t]
  linear_combination (-2*((c 0-b 0)*(d 1-b 1)-(c 1-b 1)*(d 0-b 0)))*hz

lemma ray_twice (a : E3) {z : ℂ} (hz : Complex.normSq z = 1) (c : E3) :
    ray a z (ray a z c) = c := by
  unfold ray
  rw [add_sub_cancel_right,sweep_half,sweep_half,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,unitVec_norm (by norm_num) hz]
  module

lemma ray_mem (a : E3) (z : ℂ) (k : via b c d) :
    via (ray a z b) (ray a z c) (ray a z d) := by
  obtain ⟨t,x,y,rfl⟩ := k
  refine ⟨t,x,y,?_⟩
  simp only [ray,map_sub,map_add,map_smul]
  module

lemma ray_dir (a b : E3) {z : ℂ} (hz : Complex.normSq z = 1) (t : ℝ) :
    ray a z (b+vec t z) = ray a z b + vec t z := by
  unfold ray vec
  rw [add_sub_right_comm,map_add,map_smul,sweep,axial_axis (unitVec_norm (by norm_num) hz)]
  abel

lemma ray_axis (p : sky a) {z : ℂ} (hz : Complex.normSq z = 1)
    (hr : 0 < r) (v : b = a+vec r z) : Axis a b (ray a z) := by
  have hb : sky b := v.symm ▸ p.add (vec_sky ..)
  have n : a ≠ b := by
    intro e
    rw [← e] at v
    have f : vec r z = 0 := add_left_cancel (v.symm.trans (add_zero a).symm)
    rw [vec,smul_eq_zero] at f
    have u := unitVec_norm (x:=0) (by norm_num) hz
    rw [f.resolve_left hr.ne',norm_zero] at u
    exact zero_ne_one u
  refine ⟨ray_reverses a hz,ray_twice a hz,?_,fun _ _ _ h => ray_mem a z h,?_⟩
  · intro x hx
    unfold ray sky
    rw [sweep_half,PiLp.add_apply,PiLp.sub_apply,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul,show unitVec 0 z 2 = 0 from rfl,hx,p]
    ring
  intro x hx eq
  obtain ⟨t,rfl⟩ := loc_of_zero p hb n hx eq
  rw [show loc a b t = a+vec (t*r) z by rw [v];unfold vec loc;module,ray_dir _ _ hz,ray_start]

lemma Axis.reverse {R : E3 → E3} (p : Axis a b R) : Axis b a R := by
  refine ⟨p.rev,p.inv,p.flat,p.straight,?_⟩
  intro x h k
  exact p.axis x h (by rw [spin,back a] at k;exact neg_eq_zero.mp k)

lemma ray_add (a b : E3) {z : ℂ} (hz : Complex.normSq z = 1) (t : ℝ) (w : ℂ) :
    ray a z (b + vec t (z*w)) = ray a z b + vec t (z*conj w) := by
  have k : z*z*conj (z*w) = z*conj w := by
    rw [map_mul,← mul_assoc, mul_assoc z z, Complex.mul_conj,hz,
      Complex.ofReal_one,mul_one]
  unfold ray vec
  rw [add_sub_right_comm,map_add,map_smul,reflect_vec _ hz,k]
  abel

lemma ray_sub_one (b : E3) (t : ℝ) (w : ℂ) :
    ray 0 1 (b - vec t w) = ray 0 1 b - vec t (conj w) := by
  simp only [ray,vec,sub_zero,add_zero,map_sub,reflect_vec _ Complex.normSq_one,map_smul,
    one_mul]
  
lemma vec_area (x : E3) (j k : ℝ) {z : ℂ} (u : Complex.normSq z = 1) (w : ℂ) :
    ar x (x+vec j z) (x+vec j z+vec k (z*w)) = j*k*w.im := by
  have h : horizontal 0 = 1 := by simp [horizontal]
  simp only [vec,ar,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change (x 0 + j*(horizontal 0*z.re) - x 0) *
    (x 1 + j*(horizontal 0*z.im) + k*(horizontal 0*(z*w).im) - x 1) -
    (x 1 + j*(horizontal 0*z.im) - x 1) *
    (x 0 + j*(horizontal 0*z.re) + k*(horizontal 0*(z*w).re) - x 0) = _
  simp only [h,one_mul,Complex.mul_re,Complex.mul_im]
  rw [Complex.normSq_apply] at u
  linear_combination j*k*w.im*u

lemma neg_vec (j : ℝ) (z : ℂ) : vec (-j) z = -vec j z := neg_smul ..

end Plane

end
end ChainLift

/- SixFrame -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Plane

variable {l : Fin 6 → ℝ} {a : ℕ → ℝ} {s r : Fin 6 → Bool}
  {i j : Fin 6} {z w : ℂ}


def Z (a : ℕ → ℝ) (s : Fin 6 → Bool) (i : Fin 6) :=
    twist (dotAt a i) 0 0 (s i)

lemma Zu (a : ℕ → ℝ) (s : Fin 6 → Bool) (i : Fin 6) : Complex.normSq (Z a s i) = 1 :=
  twist_unit (by norm_num) (by norm_num) (by
    unfold disk dotAt
    nlinarith [Real.cos_le_one (a i.val),Real.neg_one_le_cos (a i.val)]) _

lemma Zeq (a : ℕ → ℝ) (k : s i = r i) : Z a s i = Z a r i := by unfold Z;rw [k]
lemma Zflip (a : ℕ → ℝ) (k : s i ≠ r i) : Z a r i = conj (Z a s i) := by
  have h : r i = !(s i) := by cases u : s i <;> cases t : r i <;> simp [u,t] at k ⊢
  rw [Z,Z,h,twist_conj]

def pU (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) :=
  (0 : E3) + vec (-(l 1)) (conj (Z a s 1))
def pE (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) :=
  pU l a s + vec (-(l 0)) (conj (Z a s 1) * conj (Z a s 0))
def pT (l : Fin 6 → ℝ) := vec (l 2) 1
def pV (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) :=
  pT l + vec (l 3) (Z a s 2)
def pW (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) :=
  pV l a s + vec (l 4) (Z a s 2 * Z a s 3)
def pH (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) :=
  pW l a s + vec (l 5) (Z a s 2 * Z a s 3 * Z a s 4)

def invHead (a : ℕ → ℝ) (s : Fin 6 → Bool) := conj (bearing (turn a 0 s) 2)
def xy (a : ℕ → ℝ) (s : Fin 6 → Bool) (i : Fin 6) :=
  invHead a s * bearing (turn a 0 s) i.val
def place (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) (x : E3) :=
  yaw (invHead a s) (x - draw l a 0 s 2)
def chart (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) :=
  fun k => place l a s (draw l a 0 s k)

lemma head_unit (a : ℕ → ℝ) (s : Fin 6 → Bool) : Complex.normSq (invHead a s) = 1 := by
  rw [invHead,Complex.normSq_conj,bearing_unit (feasible_zero _)]

lemma chart_ok (u : draw l a 0 s ∈ configurations l a) :
    chart l a s ∈ configurations l a := by
  have q := turn_view u (head_unit a s) (-yaw (invHead a s) (draw l a 0 s 2))
  unfold chart place
  simpa only [map_sub,map_add,map_neg,sub_eq_add_neg] using q.target_mem

lemma step_xy (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) (i : Fin 6) :
    chart l a s i.succ - chart l a s i.castSucc = vec (l i) (xy a s i) := by
  simp only [chart,place,← map_sub,sub_sub_sub_cancel_right,step_draw,map_smul,
    direction,yaw_vec,vec,xy,Pi.zero_apply]

lemma x2 (a : ℕ → ℝ) (s : Fin 6 → Bool) : xy a s 2 = 1 := by
  change conj (bearing _ 2) * bearing _ 2 = _
  rw [mul_comm,Complex.mul_conj,bearing_unit (feasible_zero _),Complex.ofReal_one]

lemma forward_xy (a : ℕ → ℝ) (s : Fin 6 → Bool) (e : j.val = i.val+1) :
    xy a s j = xy a s i * Z a s i := by
  rw [xy,xy,bearing_link s e,← mul_assoc];rfl

lemma backward_xy (a : ℕ → ℝ) (s : Fin 6 → Bool) (e : j.val = i.val+1) :
    xy a s i = xy a s j * conj (Z a s i) := by
  rw [forward_xy _ _ e,mul_assoc,Complex.mul_conj,Zu,Complex.ofReal_one,mul_one]

variable (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool)

lemma O_eq : chart l a s 2 = 0 := by simp [chart,place]

lemma U_eq : chart l a s 1 = pU l a s := by
  have q := step_xy l a s 1
  change chart l a s 2 - chart l a s 1 = vec (l 1) (xy a s 1) at q
  rw [O_eq,backward_xy (i:=1) (j:=2) a s rfl,x2,one_mul] at q
  rw [pU,neg_vec,← q];abel

lemma E_eq : chart l a s 0 = pE l a s := by
  have q := step_xy l a s 0
  change chart l a s 1 - chart l a s 0 = vec (l 0) (xy a s 0) at q
  rw [U_eq,backward_xy (i:=0) (j:=1) a s rfl,backward_xy (i:=1) (j:=2) a s rfl,x2,one_mul] at q
  rw [pE,neg_vec,← q];abel

lemma T_eq : chart l a s 3 = pT l := by
  have q := step_xy l a s 2
  change chart l a s 3 - chart l a s 2 = vec (l 2) (xy a s 2) at q
  rw [O_eq,x2] at q
  simpa only [pT,sub_zero] using q

lemma V_eq : chart l a s 4 = pV l a s := by
  have q := step_xy l a s 3
  change chart l a s 4 - chart l a s 3 = vec (l 3) (xy a s 3) at q
  rw [T_eq,forward_xy (i:=2) (j:=3) a s rfl,x2,one_mul] at q
  rw [pV,← q];abel

lemma W_eq : chart l a s 5 = pW l a s := by
  have q := step_xy l a s 4
  change chart l a s 5 - chart l a s 4 = vec (l 4) (xy a s 4) at q
  rw [V_eq,forward_xy (i:=3) (j:=4) a s rfl,forward_xy (i:=2) (j:=3) a s rfl,x2,one_mul] at q
  rw [pW,← q];abel

lemma H_eq : chart l a s 6 = pH l a s := by
  have q := step_xy l a s 5
  change chart l a s 6 - chart l a s 5 = vec (l 5) (xy a s 5) at q
  rw [W_eq,forward_xy (i:=4) (j:=5) a s rfl,forward_xy (i:=3) (j:=4) a s rfl,forward_xy (i:=2) (j:=3) a s rfl,x2,one_mul] at q
  rw [pH,← q];abel

end Plane

end
end ChainLift

/- SixFigure -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Plane

variable {l : Fin 6 → ℝ} {a : ℕ → ℝ} {s r : Fin 6 → Bool}
  {i j : Fin 6} {z w : ℂ}

lemma step_ne {v : Fin 7 → E3} (ml : ∀ k, 0 < l k) (hv : v ∈ configurations l a)
    (i : Fin 6) : v i.castSucc ≠ v i.succ := by
  have h := hv.1 i
  intro e
  rw [e,dist_self] at h
  exact (ml i).ne h

lemma step_sep {v : Fin 7 → E3} (hv : v ∈ configurations l a)
    (i j : Fin 6) (k : i.val+1 < j.val) :
    ¬meet (v i.castSucc) (v i.succ) (v j.castSucc) (v j.succ) := by
  rintro ⟨x,q,u⟩
  exact Set.disjoint_left.mp (hv.2.2.2 i j k) q u

theorem chart_figure (ml : ∀ k, 0 < l k) (u : draw l a 0 s ∈ configurations l a) :
    Figure 0 (pU l a s) (pE l a s) (pT l) (pV l a s) (pW l a s) (pH l a s) := by
  have h := chart_ok u
  have n0 : chart l a s 0 ≠ chart l a s 1 := step_ne ml h 0
  rw [E_eq,U_eq] at n0
  have n1 : chart l a s 1 ≠ chart l a s 2 := step_ne ml h 1
  rw [U_eq,O_eq] at n1
  have n2 : chart l a s 2 ≠ chart l a s 3 := step_ne ml h 2
  rw [O_eq,T_eq] at n2
  have n3 : chart l a s 3 ≠ chart l a s 4 := step_ne ml h 3
  rw [T_eq,V_eq] at n3
  have n4 : chart l a s 4 ≠ chart l a s 5 := step_ne ml h 4
  rw [V_eq,W_eq] at n4
  have n5 : chart l a s 5 ≠ chart l a s 6 := step_ne ml h 5
  rw [W_eq,H_eq] at n5
  have r02 : ¬meet (chart l a s 0) (chart l a s 1) (chart l a s 2) (chart l a s 3) :=
    step_sep h 0 2 (by decide)
  rw [E_eq,U_eq,O_eq,T_eq] at r02
  have r03 : ¬meet (chart l a s 0) (chart l a s 1) (chart l a s 3) (chart l a s 4) :=
    step_sep h 0 3 (by decide)
  rw [E_eq,U_eq,T_eq,V_eq] at r03
  have r04 : ¬meet (chart l a s 0) (chart l a s 1) (chart l a s 4) (chart l a s 5) :=
    step_sep h 0 4 (by decide)
  rw [E_eq,U_eq,V_eq,W_eq] at r04
  have r05 : ¬meet (chart l a s 0) (chart l a s 1) (chart l a s 5) (chart l a s 6) :=
    step_sep h 0 5 (by decide)
  rw [E_eq,U_eq,W_eq,H_eq] at r05
  have r13 : ¬meet (chart l a s 1) (chart l a s 2) (chart l a s 3) (chart l a s 4) :=
    step_sep h 1 3 (by decide)
  rw [U_eq,O_eq,T_eq,V_eq] at r13
  have r14 : ¬meet (chart l a s 1) (chart l a s 2) (chart l a s 4) (chart l a s 5) :=
    step_sep h 1 4 (by decide)
  rw [U_eq,O_eq,V_eq,W_eq] at r14
  have r15 : ¬meet (chart l a s 1) (chart l a s 2) (chart l a s 5) (chart l a s 6) :=
    step_sep h 1 5 (by decide)
  rw [U_eq,O_eq,W_eq,H_eq] at r15
  have r24 : ¬meet (chart l a s 2) (chart l a s 3) (chart l a s 4) (chart l a s 5) :=
    step_sep h 2 4 (by decide)
  rw [O_eq,T_eq,V_eq,W_eq] at r24
  have r25 : ¬meet (chart l a s 2) (chart l a s 3) (chart l a s 5) (chart l a s 6) :=
    step_sep h 2 5 (by decide)
  rw [O_eq,T_eq,W_eq,H_eq] at r25
  have r35 : ¬meet (chart l a s 3) (chart l a s 4) (chart l a s 5) (chart l a s 6) :=
    step_sep h 3 5 (by decide)
  rw [T_eq,V_eq,W_eq,H_eq] at r35
  have o := sky_zero
  have x : sky (pU l a s) := o.add (vec_sky ..)
  have y : sky (pT l) := vec_sky .. 
  have z : sky (pV l a s) := y.add (vec_sky ..)
  have w : sky (pW l a s) := z.add (vec_sky ..)
  refine ⟨o,x,x.add (vec_sky ..),y,z,w,w.add (vec_sky ..),
    n0.symm,n1.symm,n2,n3,n4,n5,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun p => r02 (meet.flip p)
  · exact fun p => r03 (meet.flip (meet.symm p))
  · exact fun p => r04 (meet.flip p)
  · exact fun p => r05 (meet.flip p)
  · exact fun p => r13 (meet.flip (meet.symm p))
  · exact fun p => r14 (meet.flip p)
  · exact fun p => r15 (meet.flip p)
  · exact fun p => r24 p
  · exact fun p => r25 p
  · exact fun p => r35 (meet.symm p)

end Plane

end
end ChainLift

/- SixContact -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Plane

open Fold

variable {l : Fin 6 → ℝ} {a : ℕ → ℝ} {s r : Fin 6 → Bool}
  {i j : Fin 6} {z w : ℂ}


lemma off_axis {v : Fin 7 → E3} {u X : E3} (hu : ‖u‖ = 1) (hor : u 2 = 0)
    (flat : ∀ k, v k 2 = 0) (top : opening v i u 1 1 ∈ configurations l a)
    {k n : Fin 6} (f : k ≤ i) (g : i < n) (w : k.val+1 < n.val)
    (d : X ∈ edge v k ∩ edge v n) :
    perp u (X-v i.succ) 2 ≠ 0 := by
  intro r
  obtain ⟨b,y⟩ := point_eq d.1
  obtain ⟨c,x⟩ := point_eq d.2
  have e : (X-v i.succ) 2 = 0 := by
    rw [PiLp.sub_apply,← x,point_level flat,flat,sub_zero]
  have j : sweep u 1 (1/2) (X-v i.succ) 2 = 0 := by
    rw [sweep_height,rateAt,r,e,hor]
    ring
  have p := (level_fixed hu (by norm_num : (1:ℝ)^2 = 1) hor e
    (by norm_num : (0:ℝ)<1/2) (by norm_num) j).2
  have ne := Set.disjoint_left.mp (top.2.2.2 k n w)
    (point_mem _ k b : pointOn (opening v i u 1 1) k b ∈ edge (opening v i u 1 1) k)
  apply ne
  rw [point_front f,y]
  have h := point_back (v:=v) (u:=u) (ε:=1) (t:=1) g c
  rw [x,p,sub_add_cancel] at h
  exact h ▸ point_mem (opening v i u 1 1) n c

lemma place_edge {X : E3} (p : X ∈ edge (draw l a 0 s) i) :
    place l a s X ∈ edge (chart l a s) i := by
  rw [edge,segment_eq_image] at p ⊢
  obtain ⟨t,u,rfl⟩ := p
  refine ⟨t,u,?_⟩
  simp only [place,chart,map_add,map_sub,map_smul]
  module

lemma area_place (l : Fin 6 → ℝ) (a : ℕ → ℝ) (s : Fin 6 → Bool) (x y z : E3) :
    ar (place l a s x) (place l a s y) (place l a s z) = ar x y z := by
  let u := invHead a s
  let v := draw l a 0 s 2
  have h : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply]
    exact head_unit a s
  have k (p : E3) : place l a s p 0 = u.re*(p 0-v 0)-u.im*(p 1-v 1) := rfl
  have t (p : E3) : place l a s p 1 = u.im*(p 0-v 0)+u.re*(p 1-v 1) := rfl
  unfold ar
  simp only [k,t]
  linear_combination ((y 0-x 0)*(z 1-x 1)-(y 1-x 1)*(z 0-x 0))*h

lemma ar_step {u v w : E3} {j : ℝ} (k : v-u=j • w) (X : E3) :
    ar u v X = j * perp w (X-v) 2 := by
  have h := congrArg (fun v : E3 => v 0) k
  have t := congrArg (fun v : E3 => v 1) k
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at h t
  rw [spin,perp_z,ar,PiLp.sub_apply,PiLp.sub_apply]
  linear_combination (X 1-v 1)*h - (X 0-v 0)*t

theorem crossing (ml : ∀ k, 0 < l k) (p : proper 6 a)
    (bad : ¬connects l a) (mid : i = 2 ∨ i = 3)
    (u : draw l a 0 (turnTail i s) ∈ configurations l a)
    (ε : ℝ) (h : ε^2 = 1) :
    ∃ k n : Fin 6, k < i ∧ i < n ∧ ∃ X ∈ edge (chart l a s) k ∩ edge (chart l a s) n,
      0 < ε * ar (chart l a s i.castSucc) (chart l a s i.succ) X := by
  have y : ¬ on_one_side (draw l a 0 s) i (direction a 0 s i) (-ε) :=
    fun z => bad (six_spin ml p mid (by rwa [neg_sq]) u z)
  unfold on_one_side at y
  push Not at y
  obtain ⟨k,n,b,g,r,x,m,t⟩ := y
  have v : opening (draw l a 0 s) i (direction a 0 s i) 1 1 ∈ configurations l a :=
    by rwa [open_half]
  have flat : ∀ k, draw l a 0 s k 2 = 0 := by intro j;simp [draw_height,total]
  have w := off_axis (length_ok (feasible_zero a) _ _) rfl flat v b g r m
  have strict : k < i := by
    apply lt_of_le_of_ne b
    rintro rfl
    apply w
    have z := on_axis (a:=draw l a 0 s k.castSucc) (b:=draw l a 0 s k.succ) m.1
    rw [ar_step (step_draw _ _ _ _ _)] at z
    exact (mul_eq_zero.mp z).resolve_left (ml k).ne'
  refine ⟨k,n,strict,g,place l a s x,⟨place_edge m.1,place_edge m.2⟩,?_⟩
  unfold chart
  rw [area_place,ar_step (step_draw _ _ _ _ _),mul_left_comm]
  apply mul_pos (ml _)
  have q : ε ≠ 0 := by rintro rfl;norm_num at h
  rw [neg_mul] at t
  exact lt_of_le_of_ne (neg_nonpos.mp t) (Ne.symm (mul_ne_zero q w))

end Plane

end
end ChainLift

/- SixDiagram -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Plane

variable {l : Fin 6 → ℝ} {a : ℕ → ℝ} {s r : Fin 6 → Bool}
  {i j : Fin 6} {z w : ℂ}

variable {v : Fin 7 → E3} {t : E3}

lemma left_short (h : i < 2) (k : t ∈ edge v i) : short t (v 2) (v 1) (v 0) := by
  unfold short
  rw [segment_symm (𝕜:=ℝ) (v 2), segment_symm (𝕜:=ℝ) (v 1) (v 0)]
  have d : i = 0 ∨ i = 1 := by omega
  rcases d with rfl|rfl
  · exact Or.inr k
  exact Or.inl k

lemma left_long (h : i < 3) (k : t ∈ edge v i) : long t (v 3) (v 2) (v 1) (v 0) := by
  unfold long
  rw [segment_symm (𝕜:=ℝ) (v 3),segment_symm (𝕜:=ℝ) (v 2) (v 1),segment_symm (𝕜:=ℝ) (v 1) (v 0)]
  have d : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases d with rfl|rfl|rfl
  · exact Or.inr (Or.inr k)
  · exact Or.inr (Or.inl k)
  exact Or.inl k

lemma right_long (h : 2 < i) (k : t ∈ edge v i) : long t (v 3) (v 4) (v 5) (v 6) := by
  have d : i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases d with rfl|rfl|rfl
  · exact Or.inl k
  · exact Or.inr (Or.inl k)
  exact Or.inr (Or.inr k)

lemma right_short (h : 3 < i) (k : t ∈ edge v i) : short t (v 4) (v 5) (v 6) := by
  have d : i = 4 ∨ i = 5 := by omega
  rcases d with rfl|rfl
  · exact Or.inl k
  exact Or.inr k

theorem cut_left (ml : ∀ k, 0 < l k) (p : proper 6 a) (bad : ¬connects l a)
    (hv : draw l a 0 (turnTail 2 s) ∈ configurations l a) :
    divided 0 (pU l a s) (pE l a s) (pT l) (pV l a s) (pW l a s) (pH l a s) := by
  let v := chart l a s
  have cut (e : ℝ) (h : e^2=1) : ∃ x, short x (v 2) (v 1) (v 0) ∧
      long x (v 3) (v 4) (v 5) (v 6) ∧ 0 < e * ar (v 2) (v 3) x := by
    obtain ⟨k,n,b,g,x,m,t⟩ := crossing ml p bad (Or.inl rfl) hv e h
    exact ⟨x,left_short b m.1,right_long g m.2,t⟩
  have u := cut 1 (by norm_num)
  have w := cut (-1) (by norm_num)
  simp only [v,O_eq,U_eq,E_eq,T_eq,V_eq,W_eq,H_eq,one_mul,neg_mul,neg_pos] at u w
  exact ⟨u,w⟩

theorem cut_right (ml : ∀ k, 0 < l k) (p : proper 6 a) (bad : ¬connects l a)
    (hv : draw l a 0 (turnTail 3 s) ∈ configurations l a) :
    divided (pV l a s) (pW l a s) (pH l a s) (pT l) 0 (pU l a s) (pE l a s) := by
  let v := chart l a s
  have cut (e : ℝ) (h : e^2=1) : ∃ x, short x (v 4) (v 5) (v 6) ∧
      long x (v 3) (v 2) (v 1) (v 0) ∧ 0 < e * ar (v 4) (v 3) x := by
    obtain ⟨k,n,b,g,x,m,t⟩ := crossing ml p bad (Or.inr rfl) hv (-e) (by rwa [neg_sq])
    refine ⟨x,right_short g m.2,left_long b m.1,?_⟩
    change 0 < -e * ar (v 3) (v 4) x at t
    rw [spin (v 4),back (v 3),mul_neg,← neg_mul]
    exact t
  have u := cut 1 (by norm_num)
  have w := cut (-1) (by norm_num)
  simp only [v,O_eq,U_eq,E_eq,T_eq,V_eq,W_eq,H_eq,one_mul,neg_mul,neg_pos] at u w
  exact ⟨u,w⟩

end Plane

end
end ChainLift

/- SixMirror -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Plane

variable {l : Fin 6 → ℝ} {a : ℕ → ℝ} {s r : Fin 6 → Bool}
  {i j : Fin 6} {z w : ℂ}

lemma sameU (l : Fin 6 → ℝ) (a : ℕ → ℝ) (u : s 1 = r 1) :
    pU l a r = pU l a s := by rw [pU,pU,Zeq _ u]

lemma sameE (l : Fin 6 → ℝ) (a : ℕ → ℝ) (u : s 1 = r 1) (u' : s 0 = r 0) :
    pE l a r = pE l a s := by rw [pE,pE,sameU _ _ u,Zeq _ u,Zeq _ u']

lemma sameV (l : Fin 6 → ℝ) (a : ℕ → ℝ) (v : s 2 = r 2) :
    pV l a r = pV l a s := by rw [pV,pV,Zeq _ v]

lemma sameW (l : Fin 6 → ℝ) (a : ℕ → ℝ) (v : s 2 = r 2) (w : s 3 = r 3) :
    pW l a r = pW l a s := by rw [pW,pW,sameV _ _ v,Zeq _ v,Zeq _ w]

lemma sameH (l : Fin 6 → ℝ) (a : ℕ → ℝ) (v : s 2 = r 2) (w : s 3 = r 3) (h : s 4 = r 4) :
    pH l a r = pH l a s := by rw [pH,pH,sameW _ _ v w,Zeq _ v,Zeq _ w,Zeq _ h]

lemma flipU (l : Fin 6 → ℝ) (a : ℕ → ℝ) (u : s 1 ≠ r 1) :
    pU l a r = ray 0 1 (pU l a s) := by
  rw [pU,pU,Zflip _ u,neg_vec,neg_vec,← sub_eq_add_neg,← sub_eq_add_neg,
    ray_sub_one,ray_start]

lemma flipE (l : Fin 6 → ℝ) (a : ℕ → ℝ) (u : s 1 ≠ r 1) (u' : s 0 ≠ r 0) :
    pE l a r = ray 0 1 (pE l a s) := by
  rw [pE,pE,flipU _ _ u,Zflip _ u,Zflip _ u',neg_vec,neg_vec,
    ← sub_eq_add_neg,← sub_eq_add_neg,ray_sub_one,map_mul]

lemma flipW (l : Fin 6 → ℝ) (a : ℕ → ℝ) (v : s 2 = r 2) (w : s 3 ≠ r 3) :
    pW l a r = ray (pT l) (Z a s 2) (pW l a s) := by
  rw [pW,pW,sameV _ _ v,← Zeq _ v,Zflip _ w,ray_add _ _ (Zu ..),
    pV,ray_dir _ _ (Zu ..),ray_start]

lemma flipH (l : Fin 6 → ℝ) (a : ℕ → ℝ) (v : s 2 = r 2)
    (w : s 3 ≠ r 3) (h : s 4 ≠ r 4) :
    pH l a r = ray (pT l) (Z a s 2) (pH l a s) := by
  rw [pH,pH,flipW _ _ v w,← Zeq _ v,Zflip _ w,Zflip _ h,mul_assoc,mul_assoc,
    ray_add _ _ (Zu ..),map_mul]

lemma signedE (l : Fin 6 → ℝ) (a : ℕ → ℝ) (u : s 0 = r 0) :
    ar 0 (pU l a r) (pE l a r) = ar 0 (pU l a s) (pE l a s) := by
  have unit (q : Fin 6 → Bool) : Complex.normSq (conj (Z a q 1)) = 1 := by
    rw [Complex.normSq_conj,Zu]
  unfold pE pU
  rw [vec_area _ _ _ (unit r),vec_area _ _ _ (unit s),Zeq a u]

lemma signedH (l : Fin 6 → ℝ) (a : ℕ → ℝ) (h : s 4 ≠ r 4) :
    ar (pV l a r) (pW l a r) (pH l a r) = -ar (pV l a s) (pW l a s) (pH l a s) := by
  have unit (q : Fin 6 → Bool) : Complex.normSq (Z a q 2 * Z a q 3) = 1 := by
    rw [map_mul,Zu,Zu,mul_one]
  unfold pH pW
  rw [vec_area _ _ _ (unit r),vec_area _ _ _ (unit s),Zflip a h,Complex.conj_im,mul_neg]

lemma tail_twice (j : Fin 6) (s : Fin 6 → Bool) : turnTail j (turnTail j s) = s := by
  funext i
  by_cases k : i < j <;> simp [turnTail,k]

end Plane

end
end ChainLift

/- SixStruck -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Plane

variable {l : Fin 6 → ℝ} {a : ℕ → ℝ} {s r : Fin 6 → Bool}
  {i j : Fin 6} {z w : ℂ}

theorem bad_left (ml : ∀ k, 0 < l k) (p : proper 6 a)
    (bad : ¬connects l a) (u : draw l a 0 s ∈ configurations l a) :
    divided 0 (ray 0 1 (pU l a s)) (ray 0 1 (pE l a s)) (pT l)
      (pV l a s) (pW l a s) (pH l a s) := by
  let q := turnTail 2 (mirror s)
  have k : draw l a 0 (turnTail 2 q) ∈ configurations l a := by
    rw [show turnTail 2 q = mirror s from tail_twice _ _]
    exact (mirror_move u).target_mem
  have h := cut_left ml p bad k
  have m : s 1 ≠ q 1 := by simp [q,mirror,turnTail,show (1:Fin 6) < 2 by decide]
  have n : s 0 ≠ q 0 := by simp [q,mirror,turnTail,show (0:Fin 6) < 2 by decide]
  have t : s 2 = q 2 := by simp [q,mirror,turnTail]
  have z : s 3 = q 3 := by simp [q,mirror,turnTail,show ¬(3:Fin 6) < 2 by decide]
  have j : s 4 = q 4 := by simp [q,mirror,turnTail,show ¬(4:Fin 6) < 2 by decide]
  rwa [flipU _ _ m,flipE _ _ m n,sameV _ _ t,sameW _ _ t z,sameH _ _ t z j] at h

theorem bad_right (ml : ∀ k, 0 < l k) (p : proper 6 a)
    (bad : ¬connects l a) (u : draw l a 0 s ∈ configurations l a) :
    divided (pV l a s) (ray (pT l) (Z a s 2) (pW l a s))
      (ray (pT l) (Z a s 2) (pH l a s)) (pT l) 0 (pU l a s) (pE l a s) := by
  let q := turnTail 3 s
  have k : draw l a 0 (turnTail 3 q) ∈ configurations l a := by
    rwa [show turnTail 3 q = s from tail_twice _ _]
  have h := cut_right ml p bad k
  have m : s 1 = q 1 := by simp [q,turnTail,show (1:Fin 6) < 3 by decide]
  have n : s 0 = q 0 := by simp [q,turnTail,show (0:Fin 6) < 3 by decide]
  have t : s 2 = q 2 := by simp [q,turnTail,show (2:Fin 6) < 3 by decide]
  have z : s 3 ≠ q 3 := by simp [q,turnTail]
  have j : s 4 ≠ q 4 := by simp [q,turnTail,show ¬(4:Fin 6) < 3 by decide]
  rwa [sameV _ _ t,flipW _ _ t z,flipH _ _ t z j,sameU _ _ m,sameE _ _ m n] at h

theorem situation (ml : ∀ k, 0 < l k) (p : proper 6 a)
    (bad : ¬connects l a) (u : draw l a 0 s ∈ configurations l a) :
    ∃ I K, Scene 0 (pU l a s) (pE l a s) (pT l) (pV l a s) (pW l a s) (pH l a s)
      (ray 0 1) (ray (pT l) (Z a s 2)) I K := by
  have f := chart_figure ml u
  have left : Axis 0 (pT l) (ray 0 1) :=
    ray_axis sky_zero Complex.normSq_one (ml 2) (by rw [zero_add];rfl)
  have right : Axis (pV l a s) (pT l) (ray (pT l) (Z a s 2)) :=
    (ray_axis f.sT (Zu a s 2) (ml 3) (b:=pV l a s) rfl).reverse
  obtain ⟨I,x⟩ := marked left f.sO f.sT f.sU f.sE f.dUEOT (bad_left ml p bad u)
  have d : ¬meet (pW l a s) (pH l a s) (pV l a s) (pT l) := by
    unfold meet
    rw [segment_symm (𝕜:=ℝ) (pV l a s) (pT l)]
    exact f.dWHTV
  obtain ⟨K,y⟩ := marked right f.sV f.sT f.sW f.sH d (bad_right ml p bad u)
  exact ⟨I,K,f,left,right,x,y⟩

theorem aligned (ml : ∀ k, 0 < l k) (p : proper 6 a)
    (u : draw l a 0 s ∈ configurations l a) (v : draw l a 0 r ∈ configurations l a)
    (h1 : s 1 ≠ r 1) (h2 : s 2 = r 2) (h3 : s 3 = r 3) : connects l a := by
  by_contra bad
  obtain ⟨I,K,A⟩ := situation ml p bad u
  obtain ⟨J,Q,B⟩ := situation ml p bad v
  rw [flipU _ _ h1,sameV _ _ h2,sameW _ _ h2 h3,← Zeq _ h2] at B
  refine no_pair A B ?_ ?_
  · by_cases z : s 0 = r 0
    · have f := signedE l a z
      rw [flipU _ _ h1] at f
      exact Or.inr f
    exact Or.inl (flipE l a h1 z)
  by_cases t : s 4 = r 4
  · exact Or.inl (sameH l a h2 h3 t)
  have f := signedH l a t
  rw [sameV _ _ h2,sameW _ _ h2 h3] at f
  exact Or.inr f

end Plane

end
end ChainLift

/- SixFlat -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Plane

variable {l : Fin 6 → ℝ} {a : ℕ → ℝ} {s r : Fin 6 → Bool}
  {i j : Fin 6} {z w : ℂ}

lemma back_flat {b : ℕ → ℝ} (d : reversed 6 a b)
    (u : draw l a 0 s ∈ configurations l a) :
    JoinedIn (configurations (backwards l) b)
      (otherEnd (draw l a 0 s)) (draw (backwards l) b 0 (fromEnd s)) := by
  change JoinedIn (configurations (backwards l) b)
    (otherEnd (draw l a (evenH 6 0) s)) (draw (backwards l) b (evenH 6 0) (fromEnd s))
  have bz : feasible a (evenH 6 0) := feasible_zero a
  let first : Fin 6 := ⟨0,(Nat.zero_le (0:Fin 6).val).trans_lt (0:Fin 6).isLt⟩
  let z := conj (bearing (turn a (evenH 6 0) s) first.rev.val)
  let v := otherEnd (draw l a (evenH 6 0) s)
  have h : Complex.normSq z = 1 := by
    unfold z
    rw [Complex.normSq_conj,bearing_unit bz]
  have g (i : Fin 6) (e : i.val = 0) : z*bearing (turn a (evenH 6 0) s) i.rev.val = 1 := by
    rw [show i = first from Fin.ext e]
    unfold z
    rw [← Complex.normSq_eq_conj_mul_self,bearing_unit bz,Complex.ofReal_one]
  have eq : (fun n => yaw z (v n) + -(yaw z (v 0))) =
      draw (backwards l) b (evenH 6 0) (fromEnd s) := by
    apply same_sides
    · simp [draw,integral]
    intro i
    unfold side
    rw [add_sub_add_right_eq_sub,← map_sub,step_draw]
    have r : v i.succ - v i.castSucc = l i.rev • direction a (evenH 6 0) s i.rev := by
      exact (side_other _ _).trans (step_draw _ _ _ _ _)
    rw [r,map_smul,direction,direction,yaw_vec,align_bearing d bz s g i]
    rfl
  rw [← eq]
  exact turn_view (other_valid d u) h _


lemma agree_center (ml : ∀ k, 0 < l k) (p : proper 6 a)
    (u : draw l a 0 s ∈ configurations l a) (v : draw l a 0 r ∈ configurations l a)
    (c : s 2 = r 2) (q : ¬(s 1 = s 3 ↔ r 1 = r 3)) : connects l a := by
  by_cases z : s 1 = r 1
  · have j : s 3 ≠ r 3 := by
      intro w
      exact q (by rw [z,w])
    have d := reverse_of 6 a
    have a1 := back_flat d u
    have a2 := back_flat d v
    have k : fromEnd s 1 ≠ fromEnd r 1 := by
      change (!(s 3)) ≠ (!(r 3))
      simpa using j
    have h : fromEnd s 2 = fromEnd r 2 := by
      change (!(s 2)) = (!(r 2))
      rw [c]
    have w : fromEnd s 3 = fromEnd r 3 := by
      change (!(s 1)) = (!(r 1))
      rw [z]
    have ok := aligned (l:=backwards l) (fun k => ml k.rev) (p.rev d) a1.target_mem a2.target_mem k h w
    have f (b : Fin 6 → Bool) : IsFlat (otherEnd (draw l a 0 b)) := by
      apply Fold.drawn_flat
      intro i
      simp [otherEnd,draw_height,total]
    have g := other_path d.symm (ok _ _ a1.source_mem a2.source_mem (f s) (f r))
    rw [backwards_back,other_twice,other_twice] at g
    exact six_motion ml p q g
  have j : s 3 = r 3 := by
    cases z1 : s 1 <;> cases z2 : r 1 <;> cases z3 : s 3 <;> cases z4 : r 3 <;>
      simp [z1,z2,z3,z4] at q z ⊢
  exact aligned ml p u v z c j

/-- Theorem G. Arbitrary six positive lengths and arbitrary five angles in (0,π].
The four finite impossibilities are ordinary proof terms in the four Case files. -/
theorem six_flat (ml : ∀ k, 0 < l k) (p : proper 6 a) : connects l a := by
  by_contra bad
  apply bad
  apply six_edges ml p
  rintro ⟨s,r,e,w,u,v⟩
  by_cases h : s 2 = r 2
  · exact (bad (agree_center ml p u v h (fun g => w (g.mp e)))).elim
  have t : s 2 = mirror r 2 := by
    unfold mirror
    cases x : s 2 <;> cases y : r 2 <;> simp [x,y] at h ⊢
  have k : mirror r 1 ≠ mirror r 3 := by
    cases x : r 1 <;> cases y : r 3 <;> simp [mirror,x,y] at w ⊢
  exact (bad (agree_center ml p u (mirror_move v).target_mem t (fun g => k (g.mp e)))).elim

end Plane

end
end ChainLift

#print axioms ChainLift.Plane.fatal_far
#print axioms ChainLift.Plane.fatal_near
#print axioms ChainLift.Plane.fatal_both0
#print axioms ChainLift.Plane.fatal_both1
#print axioms ChainLift.Plane.sorted_bad
#print axioms ChainLift.Plane.no_pair
#print axioms ChainLift.Plane.ray_axis
#print axioms ChainLift.Plane.chart_ok
#print axioms ChainLift.Plane.chart_figure
#print axioms ChainLift.Plane.off_axis
#print axioms ChainLift.Plane.crossing
#print axioms ChainLift.Plane.cut_left
#print axioms ChainLift.Plane.cut_right
#print axioms ChainLift.Plane.situation
#print axioms ChainLift.Plane.aligned
#print axioms ChainLift.Plane.back_flat
#print axioms ChainLift.Plane.agree_center
#print axioms ChainLift.Plane.six_flat
