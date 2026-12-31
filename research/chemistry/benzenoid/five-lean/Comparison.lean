import BaseA
import BaseB
import BaseC
import BaseD
import ForkScalar
import ForkJoin
import JoinStraight
import JoinBent
import ClusterCap
import ScalarStraight
import Lean3

/- Weighted comparisons through five full centers.
   @bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
   The four-center induction BaseD is due to @damred.
   See the individual files for credits and the exact formulas. -/

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

namespace FiveCenter
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem four (H : Finset Cell) (hB : IsBenzenoid H) (hc : allFourClosed H) :
    GoodLoadedBody H :=
  OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.main ClusterBaseA.checked ClusterBaseB.checked ClusterBaseC.checked
    ClusterBaseD.checked H hB hc

/- Same private matrix identity and argument as the public fork reduction
   .R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1 (see the accompanying dependency list). -/
open scoped Matrix ComplexOrder BigOperators
open Matrix
private theorem sparse_matrix_eq (v:Fin 18→ℝ)(θ:Fin 7→ℝ) :
    (fun i j:Fin 12=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0) =
    (let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*E j s;let y j s:=x*E j s;!![1,x,x,0,x,0,0,0,0,0,0,0;x,1,0,0,0,x,0,x,0,0,0,0;x,0,1,0,0,0,x,0,x,0,0,0;0,0,0,1,x,0,0,0,0,0,x,x;x,0,0,x,1,0,0,0,0,x,0,0;0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(p 3 0 (1)),0,0,0,0;0,0,x,0,0,p 4 1 (-1),1+d 4+d 5,0,-(p 7 2 (1)),0,0,0;0,x,0,0,0,-(p 3 0 (-1)),0,1+d 2+d 8,0,p 8 3 (1),0,0;0,0,x,0,0,0,-(p 7 2 (-1)),0,1+d 6,0,y 4 (1),0;0,0,0,0,x,0,0,p 8 3 (-1),0,1+d 8+d 9,0,-(I*(p 11 5 (1)));0,0,0,x,0,0,0,0,y 4 (-1),0,1+d 12,-(p 14 6 (1));0,0,0,x,0,0,0,0,0,-(I*(p 11 5 (-1))),-(p 14 6 (-1)),1+d 10+d 13] : Matrix (Fin 12) (Fin 12) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem no_arm (H : Finset Cell) (hB : IsBenzenoid H)
    (hc : extensionsClosed H) (hn : noLongArm H) : GoodLoadedBody H := by
  refine weighted_induction (ClusterForkJoin.checked ?_) four H hB hc hn
  intro v φ hn hl hc h0 h2 h6
  have eφ := congrArg (fun A : Matrix (Fin 12) (Fin 12) ℂ => A.det.re) (sparse_matrix_eq v φ)
  have e0 := congrArg (fun A : Matrix (Fin 12) (Fin 12) ℂ => A.det.re) (sparse_matrix_eq v 0)
  exact le_trans eφ.le (le_trans (ClusterForkScalar.checked v φ hn hl hc h0 h2 h6) e0.symm.le)

theorem weighted (H : Finset Cell) (hB : IsBenzenoid H)
    (hc : extensionsClosed H) : GoodLoadedBody H :=
  paths_weighted (JStraight.checked StraightDetProof.path_solution)
    (JBent.checked path_solution) no_arm H hB hc

theorem energy (H : Finset Cell) (hB : IsBenzenoid H) (hc : extensionsClosed H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) :=
  energy_of_loaded (weighted H hB hc) θ hθ

/-- In each connected group of full vertices allow up to five, with
no bound on the number of groups. This conclusion uses the physical
Hamiltonian of the original problem. -/
theorem energy_of_small (H : Finset Cell) (hB : IsBenzenoid H) (hc : SmallGroups H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) :=
  energy H hB (closed_of_small hc) θ hθ

end FiveCenter
#print axioms FiveCenter.energy_of_small
#print axioms FiveCenter.four
#print axioms FiveCenter.no_arm
#print axioms FiveCenter.weighted
#print axioms FiveCenter.energy
