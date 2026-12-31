import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
/-!
The actual normalized twelve-vertex scalar determinant of the five-center
fork is separated from its original physical weighted gluing and energy
comparison. The first is a concrete matrix inequality; the second is
the genuine all-region-size physical implication.
Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators

def H1 : Prop :=
  ∀ (v:Fin 18→ℝ) (φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(5,7),(6,7),(9,11),(10,11),(12,14),(13,14)]:List (Fin 18×Fin 18)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤((if i=3∨i=7∨i=14 then (1:ℚ)/2 else 1):ℝ))→v 1*v 2=v 15+(v 3)^2→v 5*v 6=v 16+(v 7)^2→v 12*v 13=v 17+(v 14)^2→let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*E j s;let y j s:=x*E j s;!![1,x,x,0,x,0,0,0,0,0,0,0;x,1,0,0,0,x,0,x,0,0,0,0;x,0,1,0,0,0,x,0,x,0,0,0;0,0,0,1,x,0,0,0,0,0,x,x;x,0,0,x,1,0,0,0,0,x,0,0;0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(p 3 0 (1)),0,0,0,0;0,0,x,0,0,p 4 1 (-1),1+d 4+d 5,0,-(p 7 2 (1)),0,0,0;0,x,0,0,0,-(p 3 0 (-1)),0,1+d 2+d 8,0,p 8 3 (1),0,0;0,0,x,0,0,0,-(p 7 2 (-1)),0,1+d 6,0,y 4 (1),0;0,0,0,0,x,0,0,p 8 3 (-1),0,1+d 8+d 9,0,-(I*(p 11 5 (1)));0,0,0,x,0,0,0,0,y 4 (-1),0,1+d 12,-(p 14 6 (1));0,0,0,x,0,0,0,0,0,-(I*(p 11 5 (-1))),-(p 14 6 (-1)),1+d 10+d 13]);(M φ).det.re≤(M 0).det.re

def H2 : Prop :=
  (∀ (v:Fin 18→ℝ) (φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(5,7),(6,7),(9,11),(10,11),(12,14),(13,14)]:List (Fin 18×Fin 18)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤((if i=3∨i=7∨i=14 then (1:ℚ)/2 else 1):ℝ))→v 1*v 2=v 15+(v 3)^2→v 5*v 6=v 16+(v 7)^2→v 12*v 13=v 17+(v 14)^2→let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*E j s;let y j s:=x*E j s;!![1,x,x,0,x,0,0,0,0,0,0,0;x,1,0,0,0,x,0,x,0,0,0,0;x,0,1,0,0,0,x,0,x,0,0,0;0,0,0,1,x,0,0,0,0,0,x,x;x,0,0,x,1,0,0,0,0,x,0,0;0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(p 3 0 (1)),0,0,0,0;0,0,x,0,0,p 4 1 (-1),1+d 4+d 5,0,-(p 7 2 (1)),0,0,0;0,x,0,0,0,-(p 3 0 (-1)),0,1+d 2+d 8,0,p 8 3 (1),0,0;0,0,x,0,0,0,-(p 7 2 (-1)),0,1+d 6,0,y 4 (1),0;0,0,0,0,x,0,0,p 8 3 (-1),0,1+d 8+d 9,0,-(I*(p 11 5 (1)));0,0,0,x,0,0,0,0,y 4 (-1),0,1+d 12,-(p 14 6 (1));0,0,0,x,0,0,0,0,0,-(I*(p 11 5 (-1))),-(p 14 6 (-1)),1+d 10+d 13]);(M φ).det.re≤(M 0).det.re) → (let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  let N (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→w≠p→u≠p→L u v→L v w→L w z→L z p→False
  ∀ H,IsBenzenoid H→E H→N H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0))

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := fun a b => b a
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
