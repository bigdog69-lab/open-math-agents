import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
Separate the real normalized six-port determinant of a closed four-core
star and the protected smaller-core weighted induction base. The third
step now proves every closed four-center path component, in addition
to all smaller components and four-core stars; the complement contains
a four-center path with a genuine external adjacent full-triangle core.

Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators

def H1 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 → let X : ℂ := v 0; let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]; let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]; let e (φ : Fin 6 → ℝ) (i : Fin 6) := X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I)); let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X); (M θ).det.re≤(M 0).det.re

def H2 : Prop :=
  let V := ℤ×ℤ×Bool; let G (H : Finset (ℤ×ℤ)) : Prop := (∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ), (∀ u v,θ v u= -θ u v) → (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤W u v ∧ W u v≤W' u v) → (∀ u,1≤r u ∧ r u≤r' u) → (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) → r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t → let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ := fun i j=>(if i=j then (R i:ℂ)^2 else 0)+ Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j; ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖); ∀ H,IsBenzenoid H → (∀ u v w,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → u≠w → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) → (v≠w ∧ (cellsOf v∩cellsOf w).card=2) → (∀ a∈({u,v,w}:Finset V),cellsOf a⊆H) ∧ ∀ a∈({u,v,w}:Finset V),∀ z,cellsOf z⊆H → z∉({u,v,w}:Finset V) → (cellsOf a∩cellsOf z).card≤1) → G H

def H3 : Prop :=
  (∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 → let X : ℂ := v 0; let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]; let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]; let e (φ : Fin 6 → ℝ) (i : Fin 6) := X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I)); let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X); (M θ).det.re≤(M 0).det.re) → (let V := ℤ×ℤ×Bool; let G (H : Finset (ℤ×ℤ)) : Prop := (∀ (θ W W' : V→V→ℝ) (r r' : V→ℝ) (t : ℝ), (∀ u v,θ v u= -θ u v) → (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤W u v ∧ W u v≤W' u v) → (∀ u,1≤r u ∧ r u≤r' u) → (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) → r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) → 0<t → let M (φ A : V→V→ℝ) (R : V→ℝ) : Matrix (verts H) (verts H) ℂ := fun i j=>(if i=j then (R i:ℂ)^2 else 0)+ Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j; ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖); ∀ H,IsBenzenoid H → (∀ u v w,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → u≠w → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) → (v≠w ∧ (cellsOf v∩cellsOf w).card=2) → (∀ a∈({u,v,w}:Finset V),cellsOf a⊆H) ∧ ∀ a∈({u,v,w}:Finset V),∀ z,cellsOf z⊆H → z∉({u,v,w}:Finset V) → (cellsOf a∩cellsOf z).card≤1) → G H) → ∀ H,IsBenzenoid H → (∀ u v w z,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → cellsOf z⊆H → u≠w → v≠z → u≠z → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) → (v≠w ∧ (cellsOf v∩cellsOf w).card=2) → (w≠z ∧ (cellsOf w∩cellsOf z).card=2) → (∀ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),cellsOf a⊆H) ∧ ∀ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),∀ p,cellsOf p⊆H → p∉({u,v,w,z}:Finset (ℤ × ℤ × Bool)) → (cellsOf a∩cellsOf p).card≤1) → ∀ θ, (∀ u v,θ v u= -θ u v) → traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H4 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card → (8 ≤ H.card ∨ 27 ≤ (verts H).card) →
    (∃ u v : ℤ × ℤ × Bool, u≠v ∧ cellsOf u⊆H ∧ cellsOf v⊆H) →
    (¬ ∃ u v : ℤ × ℤ × Bool, cellsOf u⊆H ∧ cellsOf v⊆H ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      ∀ w : ℤ × ℤ × Bool,cellsOf w⊆H → w=u ∨ w=v) →
    (∃ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H ∧ cellsOf v ⊆ H ∧ u ≠ v ∧
      2 ≤ (cellsOf u ∩ cellsOf v).card) →
    ¬(∀ u v : ℤ × ℤ × Bool, cellsOf u ⊆ H → cellsOf v ⊆ H →
    (u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2) →
    ∀ w : ℤ × ℤ × Bool, cellsOf w ⊆ H → w ≠ u → w ≠ v →
      (cellsOf u ∩ cellsOf w).card ≤ 1 ∧ (cellsOf v ∩ cellsOf w).card ≤ 1) →
    ¬(∀ u v w : ℤ × ℤ × Bool,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H →
    u≠w → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) →
    (v≠w ∧ (cellsOf v∩cellsOf w).card=2) →
      (∀ a∈({u,v,w}:Finset (ℤ × ℤ × Bool)),cellsOf a⊆H) ∧
      ∀ a∈({u,v,w}:Finset (ℤ × ℤ × Bool)),∀ z : ℤ × ℤ × Bool,
        cellsOf z⊆H → z∉({u,v,w}:Finset (ℤ × ℤ × Bool)) →
        (cellsOf a∩cellsOf z).card≤1) →
    ¬(∀ u v w z,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → cellsOf z⊆H → u≠w → v≠z → u≠z → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) → (v≠w ∧ (cellsOf v∩cellsOf w).card=2) → (w≠z ∧ (cellsOf w∩cellsOf z).card=2) → (∀ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),cellsOf a⊆H) ∧ ∀ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),∀ p,cellsOf p⊆H → p∉({u,v,w,z}:Finset (ℤ × ℤ × Bool)) → (cellsOf a∩cellsOf p).card≤1) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 H hB hsize hlarge hm hno hAdj hNM hlargeCore θ hθ hbd
  by_cases hp : (∀ u v w z,cellsOf u⊆H → cellsOf v⊆H → cellsOf w⊆H → cellsOf z⊆H → u≠w → v≠z → u≠z → (u≠v ∧ (cellsOf u∩cellsOf v).card=2) → (v≠w ∧ (cellsOf v∩cellsOf w).card=2) → (w≠z ∧ (cellsOf w∩cellsOf z).card=2) → (∀ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),cellsOf a⊆H) ∧ ∀ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),∀ p,cellsOf p⊆H → p∉({u,v,w,z}:Finset (ℤ × ℤ × Bool)) → (cellsOf a∩cellsOf p).card≤1)
  · exact h3 h1 h2 H hB hp θ hθ
  · exact h4 H hB hsize hlarge hm hno hAdj hNM hlargeCore hp θ hθ hbd

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
