import PlaneRules

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026
-- Source: https://lefttosolve.com/chemistry/p/fixed-angle-chain-flat-state-connected
-- Part of the companion Lean proof. See README.md for verification instructions.

/-!
A planar obstruction would supply a Witness. The proof of impossible
below uses ordinary Lean terms. The first lemmas are geometric consequences
of the fields of Witness. Later lemmas eliminate literals by contradiction.
The companion JSON trace is unnecessary for Lean verification.
-/

/- CaseFar -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
noncomputable section
namespace Plane
namespace CaseFar

structure Witness where
  O : E3
  T : E3
  U : E3
  u : E3
  E : E3
  e : E3
  W : E3
  H : E3
  h : E3
  cOTU : ar O T U ≠ 0
  vUTE : via U T E
  vuTe : via u T e
  flipO : E3 → E3
  rOT : reverses flipO
  eqOTO : flipO O = O
  eqOTT : flipO T = T
  eqOTU : flipO U = u
  eqOTu : flipO u = U
  eqOTE : flipO E = e
  eqOTe : flipO e = E
  dOUWH : apart O T U O U W H
  dUEWH : apart O T U U E W H
  dOuWh : apart O T U O u W h
  dueWh : apart O T U u e W h
  m9 : meet O u W H ∨ meet u T W H
  m10 : meet T e W H
  m11 : meet O U W h ∨ meet U T W h
  m12 : meet T E W h

lemma d0 (w : Witness) : pos w.O w.T w.u → pos w.O w.u w.T → False :=
  fun x0 x1 => rev x0 x1

lemma d1 (w : Witness) : pos w.O w.T w.W → pos w.O w.W w.T → False :=
  fun x0 x1 => rev x0 x1

lemma d2 (w : Witness) : pos w.O w.T w.H → pos w.O w.H w.T → False :=
  fun x0 x1 => rev x0 x1

lemma d3 (w : Witness) : pos w.O w.T w.h → pos w.O w.h w.T → False :=
  fun x0 x1 => rev x0 x1

lemma d4 (w : Witness) : pos w.O w.U w.W → pos w.O w.W w.U → False :=
  fun x0 x1 => rev x0 x1

lemma d5 (w : Witness) : pos w.O w.U w.H → pos w.O w.H w.U → False :=
  fun x0 x1 => rev x0 x1

lemma d6 (w : Witness) : pos w.O w.U w.h → pos w.O w.h w.U → False :=
  fun x0 x1 => rev x0 x1

lemma d7 (w : Witness) : pos w.O w.u w.W → pos w.O w.W w.u → False :=
  fun x0 x1 => rev x0 x1

lemma d8 (w : Witness) : pos w.O w.E w.W → pos w.O w.W w.E → False :=
  fun x0 x1 => rev x0 x1

lemma d9 (w : Witness) : pos w.O w.e w.W → pos w.O w.W w.e → False :=
  fun x0 x1 => rev x0 x1

lemma d10 (w : Witness) : pos w.O w.e w.h → pos w.O w.h w.e → False :=
  fun x0 x1 => rev x0 x1

lemma d11 (w : Witness) : pos w.O w.W w.H → pos w.O w.H w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d12 (w : Witness) : pos w.O w.W w.h → pos w.O w.h w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d13 (w : Witness) : pos w.T w.U w.u → pos w.T w.u w.U → False :=
  fun x0 x1 => rev x0 x1

lemma d14 (w : Witness) : pos w.T w.U w.e → pos w.T w.e w.U → False :=
  fun x0 x1 => rev x0 x1

lemma d15 (w : Witness) : pos w.T w.U w.W → pos w.T w.W w.U → False :=
  fun x0 x1 => rev x0 x1

lemma d16 (w : Witness) : pos w.T w.U w.H → pos w.T w.H w.U → False :=
  fun x0 x1 => rev x0 x1

lemma d17 (w : Witness) : pos w.T w.u w.W → pos w.T w.W w.u → False :=
  fun x0 x1 => rev x0 x1

lemma d18 (w : Witness) : pos w.T w.e w.W → pos w.T w.W w.e → False :=
  fun x0 x1 => rev x0 x1

lemma d19 (w : Witness) : pos w.T w.W w.H → pos w.T w.H w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d20 (w : Witness) : pos w.T w.W w.h → pos w.T w.h w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d21 (w : Witness) : pos w.U w.u w.W → pos w.U w.W w.u → False :=
  fun x0 x1 => rev x0 x1

lemma d22 (w : Witness) : pos w.U w.u w.h → pos w.U w.h w.u → False :=
  fun x0 x1 => rev x0 x1

lemma d23 (w : Witness) : pos w.U w.e w.W → pos w.U w.W w.e → False :=
  fun x0 x1 => rev x0 x1

lemma d24 (w : Witness) : pos w.U w.e w.h → pos w.U w.h w.e → False :=
  fun x0 x1 => rev x0 x1

lemma d25 (w : Witness) : pos w.U w.W w.H → pos w.U w.H w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d26 (w : Witness) : pos w.U w.W w.h → pos w.U w.h w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d27 (w : Witness) : pos w.u w.e w.h → pos w.u w.h w.e → False :=
  fun x0 x1 => rev x0 x1

lemma d28 (w : Witness) : pos w.u w.W w.H → pos w.u w.H w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d29 (w : Witness) : pos w.u w.W w.h → pos w.u w.h w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d30 (w : Witness) : pos w.E w.W w.H → pos w.E w.H w.W → False :=
  fun x0 x1 => rev x0 x1

lemma d31 (w : Witness) : pos w.W w.H w.h → pos w.W w.h w.H → False :=
  fun x0 x1 => rev x0 x1

lemma d32 (w : Witness) : ¬ pos w.O w.T w.U → ¬ pos w.O w.U w.T → False :=
  fun x0 x1 => orient w.cOTU x0 x1

lemma d33 (w : Witness) : pos w.T w.E w.U → False :=
  fun x0 => via.minus w.vUTE (cy2 x0)

lemma d34 (w : Witness) : pos w.T w.U w.E → False :=
  fun x0 => via.minus' w.vUTE (cyc x0)

lemma d35 (w : Witness) : pos w.O w.U w.T → ¬ pos w.O w.U w.E → False :=
  fun x0 x1 => (x1 (cy2 ((via.first w.vUTE w.O).mp (cyc x0))))

lemma d36 (w : Witness) : pos w.T w.W w.U → ¬ pos w.U w.E w.W → False :=
  fun x0 x1 => (x1 ((via.first w.vUTE w.W).mp (cy2 x0)))

lemma d37 (w : Witness) : ¬ pos w.T w.W w.U → pos w.U w.E w.W → False :=
  fun x0 x1 => (x0 (cyc ((via.first w.vUTE w.W).mpr x1)))

lemma d38 (w : Witness) : pos w.T w.U w.W → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 => (x1 (cyc ((via.last (via.flip w.vUTE) w.W).mp x0)))

lemma d39 (w : Witness) : ¬ pos w.T w.U w.W → pos w.U w.W w.E → False :=
  fun x0 x1 => (x0 ((via.last (via.flip w.vUTE) w.W).mpr (cy2 x1)))

lemma d40 (w : Witness) : pos w.T w.E w.W → ¬ pos w.U w.E w.W → False :=
  fun x0 x1 => (x1 ((via.last w.vUTE w.W).mp x0))

lemma d41 (w : Witness) : ¬ pos w.T w.E w.W → pos w.U w.E w.W → False :=
  fun x0 x1 => (x0 ((via.last w.vUTE w.W).mpr x1))

lemma d42 (w : Witness) : pos w.T w.W w.E → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 => (x1 (cyc ((via.first (via.flip w.vUTE) w.W).mp (cy2 x0))))

lemma d43 (w : Witness) : ¬ pos w.T w.W w.E → pos w.U w.W w.E → False :=
  fun x0 x1 => (x0 (cyc ((via.first (via.flip w.vUTE) w.W).mpr (cy2 x1))))

lemma d44 (w : Witness) : ¬ pos w.T w.H w.U → pos w.U w.E w.H → False :=
  fun x0 x1 => (x0 (cyc ((via.first w.vUTE w.H).mpr x1)))

lemma d45 (w : Witness) : ¬ pos w.T w.U w.H → pos w.U w.H w.E → False :=
  fun x0 x1 => (x0 ((via.last (via.flip w.vUTE) w.H).mpr (cy2 x1)))

lemma d46 (w : Witness) : pos w.T w.E w.H → ¬ pos w.U w.E w.H → False :=
  fun x0 x1 => (x1 ((via.last w.vUTE w.H).mp x0))

lemma d47 (w : Witness) : pos w.T w.U w.h → ¬ pos w.U w.h w.E → False :=
  fun x0 x1 => (x1 (cyc ((via.last (via.flip w.vUTE) w.h).mp x0)))

lemma d48 (w : Witness) : ¬ pos w.T w.h w.E → pos w.U w.h w.E → False :=
  fun x0 x1 => (x0 (cyc ((via.first (via.flip w.vUTE) w.h).mpr (cy2 x1))))

lemma d49 (w : Witness) : pos w.T w.e w.u → False :=
  fun x0 => via.minus w.vuTe (cy2 x0)

lemma d50 (w : Witness) : pos w.T w.u w.e → False :=
  fun x0 => via.minus' w.vuTe (cyc x0)

lemma d51 (w : Witness) : pos w.O w.u w.T → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 => (x1 (cy2 ((via.first w.vuTe w.O).mp (cyc x0))))

lemma d52 (w : Witness) : ¬ pos w.O w.u w.T → pos w.O w.u w.e → False :=
  fun x0 x1 => (x0 (cy2 ((via.first w.vuTe w.O).mpr (cyc x1))))

lemma d53 (w : Witness) : ¬ pos w.O w.T w.u → pos w.O w.e w.u → False :=
  fun x0 x1 => (x0 (cy2 ((via.last (via.flip w.vuTe) w.O).mpr (cyc x1))))

lemma d54 (w : Witness) : pos w.O w.T w.e → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 => (x1 (cy2 ((via.last w.vuTe w.O).mp (cyc x0))))

lemma d55 (w : Witness) : ¬ pos w.O w.T w.e → pos w.O w.u w.e → False :=
  fun x0 x1 => (x0 (cy2 ((via.last w.vuTe w.O).mpr (cyc x1))))

lemma d56 (w : Witness) : pos w.O w.e w.T → ¬ pos w.O w.e w.u → False :=
  fun x0 x1 => (x1 (cy2 ((via.first (via.flip w.vuTe) w.O).mp (cyc x0))))

lemma d57 (w : Witness) : ¬ pos w.O w.e w.T → pos w.O w.e w.u → False :=
  fun x0 x1 => (x0 (cy2 ((via.first (via.flip w.vuTe) w.O).mpr (cyc x1))))

lemma d58 (w : Witness) : ¬ pos w.T w.U w.u → pos w.U w.u w.e → False :=
  fun x0 x1 => (x0 (cyc ((via.first w.vuTe w.U).mpr (cyc x1))))

lemma d59 (w : Witness) : pos w.T w.u w.U → ¬ pos w.U w.e w.u → False :=
  fun x0 x1 => (x1 (cy2 ((via.last (via.flip w.vuTe) w.U).mp x0)))

lemma d60 (w : Witness) : pos w.T w.e w.U → ¬ pos w.U w.u w.e → False :=
  fun x0 x1 => (x1 (cy2 ((via.last w.vuTe w.U).mp x0)))

lemma d61 (w : Witness) : ¬ pos w.T w.U w.e → pos w.U w.e w.u → False :=
  fun x0 x1 => (x0 (cyc ((via.first (via.flip w.vuTe) w.U).mpr (cyc x1))))

lemma d62 (w : Witness) : pos w.T w.W w.u → ¬ pos w.u w.e w.W → False :=
  fun x0 x1 => (x1 ((via.first w.vuTe w.W).mp (cy2 x0)))

lemma d63 (w : Witness) : ¬ pos w.T w.W w.u → pos w.u w.e w.W → False :=
  fun x0 x1 => (x0 (cyc ((via.first w.vuTe w.W).mpr x1)))

lemma d64 (w : Witness) : pos w.T w.u w.W → ¬ pos w.u w.W w.e → False :=
  fun x0 x1 => (x1 (cyc ((via.last (via.flip w.vuTe) w.W).mp x0)))

lemma d65 (w : Witness) : ¬ pos w.T w.u w.W → pos w.u w.W w.e → False :=
  fun x0 x1 => (x0 ((via.last (via.flip w.vuTe) w.W).mpr (cy2 x1)))

lemma d66 (w : Witness) : pos w.T w.e w.W → ¬ pos w.u w.e w.W → False :=
  fun x0 x1 => (x1 ((via.last w.vuTe w.W).mp x0))

lemma d67 (w : Witness) : ¬ pos w.T w.e w.W → pos w.u w.e w.W → False :=
  fun x0 x1 => (x0 ((via.last w.vuTe w.W).mpr x1))

lemma d68 (w : Witness) : pos w.T w.W w.e → ¬ pos w.u w.W w.e → False :=
  fun x0 x1 => (x1 (cyc ((via.first (via.flip w.vuTe) w.W).mp (cy2 x0))))

lemma d69 (w : Witness) : ¬ pos w.T w.W w.e → pos w.u w.W w.e → False :=
  fun x0 x1 => (x0 (cyc ((via.first (via.flip w.vuTe) w.W).mpr (cy2 x1))))

lemma d70 (w : Witness) : pos w.T w.H w.u → ¬ pos w.u w.e w.H → False :=
  fun x0 x1 => (x1 ((via.first w.vuTe w.H).mp (cy2 x0)))

lemma d71 (w : Witness) : ¬ pos w.T w.H w.u → pos w.u w.e w.H → False :=
  fun x0 x1 => (x0 (cyc ((via.first w.vuTe w.H).mpr x1)))

lemma d72 (w : Witness) : pos w.T w.u w.H → ¬ pos w.u w.H w.e → False :=
  fun x0 x1 => (x1 (cyc ((via.last (via.flip w.vuTe) w.H).mp x0)))

lemma d73 (w : Witness) : pos w.T w.e w.H → ¬ pos w.u w.e w.H → False :=
  fun x0 x1 => (x1 ((via.last w.vuTe w.H).mp x0))

lemma d74 (w : Witness) : ¬ pos w.T w.e w.H → pos w.u w.e w.H → False :=
  fun x0 x1 => (x0 ((via.last w.vuTe w.H).mpr x1))

lemma d75 (w : Witness) : ¬ pos w.T w.H w.e → pos w.u w.H w.e → False :=
  fun x0 x1 => (x0 (cyc ((via.first (via.flip w.vuTe) w.H).mpr (cy2 x1))))

lemma d76 (w : Witness) : pos w.T w.h w.u → ¬ pos w.u w.e w.h → False :=
  fun x0 x1 => (x1 ((via.first w.vuTe w.h).mp (cy2 x0)))

lemma d77 (w : Witness) : ¬ pos w.T w.h w.u → pos w.u w.e w.h → False :=
  fun x0 x1 => (x0 (cyc ((via.first w.vuTe w.h).mpr x1)))

lemma d78 (w : Witness) : ¬ pos w.T w.u w.h → pos w.u w.h w.e → False :=
  fun x0 x1 => (x0 ((via.last (via.flip w.vuTe) w.h).mpr (cy2 x1)))

lemma d79 (w : Witness) : pos w.T w.e w.h → ¬ pos w.u w.e w.h → False :=
  fun x0 x1 => (x1 ((via.last w.vuTe w.h).mp x0))

lemma d80 (w : Witness) : pos w.T w.h w.e → ¬ pos w.u w.h w.e → False :=
  fun x0 x1 => (x1 (cyc ((via.first (via.flip w.vuTe) w.h).mp (cy2 x0))))

lemma d81 (w : Witness) : pos w.O w.T w.U → ¬ pos w.O w.u w.T → False :=
  fun x0 x1 => (x1 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTT w.eqOTU x0)))

lemma d82 (w : Witness) : ¬ pos w.O w.T w.U → pos w.O w.u w.T → False :=
  fun x0 x1 => (x0 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTu w.eqOTT x1)))

lemma d83 (w : Witness) : pos w.O w.U w.T → ¬ pos w.O w.T w.u → False :=
  fun x0 x1 => (x1 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTU w.eqOTT x0)))

lemma d84 (w : Witness) : pos w.O w.T w.E → ¬ pos w.O w.e w.T → False :=
  fun x0 x1 => (x1 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTT w.eqOTE x0)))

lemma d85 (w : Witness) : ¬ pos w.O w.T w.E → pos w.O w.e w.T → False :=
  fun x0 x1 => (x0 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTe w.eqOTT x1)))

lemma d86 (w : Witness) : pos w.O w.E w.T → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 => (x1 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTE w.eqOTT x0)))

lemma d87 (w : Witness) : ¬ pos w.O w.E w.T → pos w.O w.T w.e → False :=
  fun x0 x1 => (x0 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTT w.eqOTe x1)))

lemma d88 (w : Witness) : pos w.O w.U w.E → ¬ pos w.O w.e w.u → False :=
  fun x0 x1 => (x1 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTU w.eqOTE x0)))

lemma d89 (w : Witness) : pos w.O w.E w.U → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 => (x1 (cy2 (reflect_pos w.rOT w.eqOTO w.eqOTE w.eqOTU x0)))

lemma d90 (w : Witness) : wall w.O w.U w.W w.H → ¬ pos w.O w.U w.W → False :=
  fun x0 x1 => (x1 (wall.i x0))

lemma d91 (w : Witness) : wall w.O w.U w.W w.H → ¬ pos w.O w.U w.H → False :=
  fun x0 x1 => (x1 (wall.j x0))

lemma d92 (w : Witness) : wall w.U w.O w.W w.H → ¬ pos w.O w.W w.U → False :=
  fun x0 x1 => (x1 (cyc (wall.i x0)))

lemma d93 (w : Witness) : wall w.U w.O w.W w.H → ¬ pos w.O w.H w.U → False :=
  fun x0 x1 => (x1 (cyc (wall.j x0)))

lemma d94 (w : Witness) : wall w.W w.H w.O w.U → ¬ pos w.O w.W w.H → False :=
  fun x0 x1 => (x1 (cy2 (wall.i x0)))

lemma d95 (w : Witness) : wall w.W w.H w.O w.U → ¬ pos w.U w.W w.H → False :=
  fun x0 x1 => (x1 (cy2 (wall.j x0)))

lemma d96 (w : Witness) : wall w.H w.W w.O w.U → ¬ pos w.O w.H w.W → False :=
  fun x0 x1 => (x1 (cy2 (wall.i x0)))

lemma d97 (w : Witness) : wall w.H w.W w.O w.U → ¬ pos w.U w.H w.W → False :=
  fun x0 x1 => (x1 (cy2 (wall.j x0)))

lemma d98 (w : Witness) : block w.T w.O w.U w.W w.H → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 => (x1 (cyc (block.i x0)))

lemma d99 (w : Witness) : block w.T w.O w.U w.W w.H → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d100 (w : Witness) : block w.T w.W w.H w.O w.U → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 => (x1 (cy2 (block.i x0)))

lemma d101 (w : Witness) : block w.T w.W w.H w.O w.U → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d102 (w : Witness) : ¬ wall w.O w.U w.W w.H → ¬ wall w.U w.O w.W w.H → ¬ wall w.W w.H w.O w.U → ¬ wall w.H w.W w.O w.U → ¬ block w.T w.O w.U w.W w.H → ¬ block w.T w.W w.H w.O w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => (Or.elim w.dOUWH x0 (fun e => (Or.elim e x1 (fun e => (Or.elim e x2 (fun e => (Or.elim e x3 (fun e => (Or.elim e noA (fun e => (Or.elim e noC (fun e => (Or.elim e x4 (fun e => (Or.elim e x5 (fun e => (Or.elim e noB (fun e => (noD e)))))))))))))))))))

lemma d103 (w : Witness) : wall w.U w.E w.W w.H → ¬ pos w.U w.E w.W → False :=
  fun x0 x1 => (x1 (wall.i x0))

lemma d104 (w : Witness) : wall w.U w.E w.W w.H → ¬ pos w.U w.E w.H → False :=
  fun x0 x1 => (x1 (wall.j x0))

lemma d105 (w : Witness) : wall w.E w.U w.W w.H → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 => (x1 (cyc (wall.i x0)))

lemma d106 (w : Witness) : wall w.E w.U w.W w.H → ¬ pos w.U w.H w.E → False :=
  fun x0 x1 => (x1 (cyc (wall.j x0)))

lemma d107 (w : Witness) : wall w.W w.H w.U w.E → ¬ pos w.U w.W w.H → False :=
  fun x0 x1 => (x1 (cy2 (wall.i x0)))

lemma d108 (w : Witness) : wall w.W w.H w.U w.E → ¬ pos w.E w.W w.H → False :=
  fun x0 x1 => (x1 (cy2 (wall.j x0)))

lemma d109 (w : Witness) : wall w.H w.W w.U w.E → ¬ pos w.U w.H w.W → False :=
  fun x0 x1 => (x1 (cy2 (wall.i x0)))

lemma d110 (w : Witness) : wall w.H w.W w.U w.E → ¬ pos w.E w.H w.W → False :=
  fun x0 x1 => (x1 (cy2 (wall.j x0)))

lemma d111 (w : Witness) : block w.O w.U w.E w.W w.H → ¬ pos w.O w.U w.W → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d112 (w : Witness) : block w.O w.U w.E w.W w.H → ¬ pos w.O w.E w.W → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d113 (w : Witness) : block w.O w.U w.E w.W w.H → ¬ pos w.O w.E w.H → False :=
  fun x0 x1 => (x1 (block.l x0))

lemma d114 (w : Witness) : block w.O w.W w.H w.U w.E → ¬ pos w.O w.W w.U → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d115 (w : Witness) : block w.O w.W w.H w.U w.E → ¬ pos w.O w.W w.E → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d116 (w : Witness) : block w.O w.W w.H w.U w.E → ¬ pos w.O w.H w.U → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d117 (w : Witness) : block w.O w.W w.H w.U w.E → ¬ pos w.O w.H w.E → False :=
  fun x0 x1 => (x1 (block.l x0))

lemma d118 (w : Witness) : block w.T w.U w.E w.W w.H → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d119 (w : Witness) : block w.T w.U w.E w.W w.H → ¬ pos w.T w.E w.W → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d120 (w : Witness) : block w.T w.W w.H w.U w.E → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d121 (w : Witness) : block w.T w.W w.H w.U w.E → ¬ pos w.T w.W w.E → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d122 (w : Witness) : ¬ wall w.U w.E w.W w.H → ¬ wall w.E w.U w.W w.H → ¬ wall w.W w.H w.U w.E → ¬ wall w.H w.W w.U w.E → ¬ block w.O w.U w.E w.W w.H → ¬ block w.O w.W w.H w.U w.E → ¬ block w.T w.U w.E w.W w.H → ¬ block w.T w.W w.H w.U w.E → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 => (Or.elim w.dUEWH x0 (fun e => (Or.elim e x1 (fun e => (Or.elim e x2 (fun e => (Or.elim e x3 (fun e => (Or.elim e x4 (fun e => (Or.elim e x5 (fun e => (Or.elim e x6 (fun e => (Or.elim e x7 (fun e => (Or.elim e noA (fun e => (noC e)))))))))))))))))))

lemma d123 (w : Witness) : wall w.O w.u w.W w.h → ¬ pos w.O w.u w.W → False :=
  fun x0 x1 => (x1 (wall.i x0))

lemma d124 (w : Witness) : wall w.O w.u w.W w.h → ¬ pos w.O w.u w.h → False :=
  fun x0 x1 => (x1 (wall.j x0))

lemma d125 (w : Witness) : wall w.u w.O w.W w.h → ¬ pos w.O w.W w.u → False :=
  fun x0 x1 => (x1 (cyc (wall.i x0)))

lemma d126 (w : Witness) : wall w.u w.O w.W w.h → ¬ pos w.O w.h w.u → False :=
  fun x0 x1 => (x1 (cyc (wall.j x0)))

lemma d127 (w : Witness) : wall w.W w.h w.O w.u → ¬ pos w.O w.W w.h → False :=
  fun x0 x1 => (x1 (cy2 (wall.i x0)))

lemma d128 (w : Witness) : wall w.W w.h w.O w.u → ¬ pos w.u w.W w.h → False :=
  fun x0 x1 => (x1 (cy2 (wall.j x0)))

lemma d129 (w : Witness) : wall w.h w.W w.O w.u → ¬ pos w.O w.h w.W → False :=
  fun x0 x1 => (x1 (cy2 (wall.i x0)))

lemma d130 (w : Witness) : wall w.h w.W w.O w.u → ¬ pos w.u w.h w.W → False :=
  fun x0 x1 => (x1 (cy2 (wall.j x0)))

lemma d131 (w : Witness) : block w.T w.O w.u w.W w.h → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 => (x1 (cyc (block.i x0)))

lemma d132 (w : Witness) : block w.T w.O w.u w.W w.h → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d133 (w : Witness) : block w.T w.W w.h w.O w.u → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 => (x1 (cy2 (block.i x0)))

lemma d134 (w : Witness) : block w.T w.W w.h w.O w.u → ¬ pos w.O w.T w.h → False :=
  fun x0 x1 => (x1 (cy2 (block.k x0)))

lemma d135 (w : Witness) : block w.U w.O w.u w.W w.h → ¬ pos w.O w.W w.U → False :=
  fun x0 x1 => (x1 (cyc (block.i x0)))

lemma d136 (w : Witness) : block w.U w.O w.u w.W w.h → ¬ pos w.O w.h w.U → False :=
  fun x0 x1 => (x1 (cyc (block.j x0)))

lemma d137 (w : Witness) : block w.U w.O w.u w.W w.h → ¬ pos w.U w.u w.W → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d138 (w : Witness) : block w.U w.W w.h w.O w.u → ¬ pos w.O w.U w.W → False :=
  fun x0 x1 => (x1 (cy2 (block.i x0)))

lemma d139 (w : Witness) : block w.U w.W w.h w.O w.u → ¬ pos w.U w.W w.u → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d140 (w : Witness) : block w.U w.W w.h w.O w.u → ¬ pos w.O w.U w.h → False :=
  fun x0 x1 => (x1 (cy2 (block.k x0)))

lemma d141 (w : Witness) : ¬ wall w.O w.u w.W w.h → ¬ wall w.u w.O w.W w.h → ¬ wall w.W w.h w.O w.u → ¬ wall w.h w.W w.O w.u → ¬ block w.T w.O w.u w.W w.h → ¬ block w.T w.W w.h w.O w.u → ¬ block w.U w.O w.u w.W w.h → ¬ block w.U w.W w.h w.O w.u → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 => (Or.elim w.dOuWh x0 (fun e => (Or.elim e x1 (fun e => (Or.elim e x2 (fun e => (Or.elim e x3 (fun e => (Or.elim e noA (fun e => (Or.elim e noC (fun e => (Or.elim e x4 (fun e => (Or.elim e x5 (fun e => (Or.elim e x6 (fun e => (x7 e)))))))))))))))))))

lemma d142 (w : Witness) : wall w.u w.e w.W w.h → ¬ pos w.u w.e w.W → False :=
  fun x0 x1 => (x1 (wall.i x0))

lemma d143 (w : Witness) : wall w.u w.e w.W w.h → ¬ pos w.u w.e w.h → False :=
  fun x0 x1 => (x1 (wall.j x0))

lemma d144 (w : Witness) : wall w.e w.u w.W w.h → ¬ pos w.u w.W w.e → False :=
  fun x0 x1 => (x1 (cyc (wall.i x0)))

lemma d145 (w : Witness) : wall w.e w.u w.W w.h → ¬ pos w.u w.h w.e → False :=
  fun x0 x1 => (x1 (cyc (wall.j x0)))

lemma d146 (w : Witness) : wall w.W w.h w.u w.e → ¬ pos w.u w.W w.h → False :=
  fun x0 x1 => (x1 (cy2 (wall.i x0)))

lemma d147 (w : Witness) : wall w.W w.h w.u w.e → ¬ pos w.e w.W w.h → False :=
  fun x0 x1 => (x1 (cy2 (wall.j x0)))

lemma d148 (w : Witness) : wall w.h w.W w.u w.e → ¬ pos w.u w.h w.W → False :=
  fun x0 x1 => (x1 (cy2 (wall.i x0)))

lemma d149 (w : Witness) : wall w.h w.W w.u w.e → ¬ pos w.e w.h w.W → False :=
  fun x0 x1 => (x1 (cy2 (wall.j x0)))

lemma d150 (w : Witness) : block w.O w.u w.e w.W w.h → ¬ pos w.O w.u w.W → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d151 (w : Witness) : block w.O w.u w.e w.W w.h → ¬ pos w.O w.u w.h → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d152 (w : Witness) : block w.O w.u w.e w.W w.h → ¬ pos w.O w.e w.W → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d153 (w : Witness) : block w.O w.u w.e w.W w.h → ¬ pos w.O w.e w.h → False :=
  fun x0 x1 => (x1 (block.l x0))

lemma d154 (w : Witness) : block w.O w.W w.h w.u w.e → ¬ pos w.O w.W w.u → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d155 (w : Witness) : block w.O w.W w.h w.u w.e → ¬ pos w.O w.W w.e → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d156 (w : Witness) : block w.O w.W w.h w.u w.e → ¬ pos w.O w.h w.u → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d157 (w : Witness) : block w.O w.W w.h w.u w.e → ¬ pos w.O w.h w.e → False :=
  fun x0 x1 => (x1 (block.l x0))

lemma d158 (w : Witness) : block w.T w.u w.e w.W w.h → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d159 (w : Witness) : block w.T w.u w.e w.W w.h → ¬ pos w.T w.e w.W → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d160 (w : Witness) : block w.T w.W w.h w.u w.e → ¬ pos w.T w.W w.u → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d161 (w : Witness) : block w.T w.W w.h w.u w.e → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d162 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.U w.u w.W → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d163 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.U w.u w.h → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d164 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.U w.e w.W → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d165 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.U w.e w.h → False :=
  fun x0 x1 => (x1 (block.l x0))

lemma d166 (w : Witness) : block w.U w.W w.h w.u w.e → ¬ pos w.U w.W w.u → False :=
  fun x0 x1 => (x1 (block.i x0))

lemma d167 (w : Witness) : block w.U w.W w.h w.u w.e → ¬ pos w.U w.W w.e → False :=
  fun x0 x1 => (x1 (block.j x0))

lemma d168 (w : Witness) : block w.U w.W w.h w.u w.e → ¬ pos w.U w.h w.u → False :=
  fun x0 x1 => (x1 (block.k x0))

lemma d169 (w : Witness) : block w.U w.W w.h w.u w.e → ¬ pos w.U w.h w.e → False :=
  fun x0 x1 => (x1 (block.l x0))

lemma d170 (w : Witness) : ¬ wall w.u w.e w.W w.h → ¬ wall w.e w.u w.W w.h → ¬ wall w.W w.h w.u w.e → ¬ wall w.h w.W w.u w.e → ¬ block w.O w.u w.e w.W w.h → ¬ block w.O w.W w.h w.u w.e → ¬ block w.T w.u w.e w.W w.h → ¬ block w.T w.W w.h w.u w.e → ¬ block w.U w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (Or.elim w.dueWh x0 (fun e => (Or.elim e x1 (fun e => (Or.elim e x2 (fun e => (Or.elim e x3 (fun e => (Or.elim e x4 (fun e => (Or.elim e x5 (fun e => (Or.elim e x6 (fun e => (Or.elim e x7 (fun e => (Or.elim e x8 (fun e => (x9 e)))))))))))))))))))

lemma d171 (w : Witness) : meet w.O w.u w.W w.H → pos w.O w.u w.W → pos w.O w.u w.H → False :=
  fun x0 x1 x2 => meet.ban x0 x1 x2

lemma d172 (w : Witness) : meet w.O w.u w.W w.H → pos w.O w.W w.u → pos w.O w.H w.u → False :=
  fun x0 x1 x2 => meet.ban (meet.flip x0) (cy2 x1) (cy2 x2)

lemma d173 (w : Witness) : meet w.O w.u w.W w.H → pos w.O w.W w.H → pos w.u w.W w.H → False :=
  fun x0 x1 x2 => meet.ban (meet.symm x0) (cyc x1) (cyc x2)

lemma d174 (w : Witness) : meet w.O w.u w.W w.H → pos w.O w.H w.W → pos w.u w.H w.W → False :=
  fun x0 x1 x2 => meet.ban (meet.flip (meet.symm x0)) (cyc x1) (cyc x2)

lemma d175 (w : Witness) : meet w.u w.T w.W w.H → pos w.u w.W w.H → pos w.T w.W w.H → False :=
  fun x0 x1 x2 => meet.ban (meet.symm x0) (cyc x1) (cyc x2)

lemma d176 (w : Witness) : meet w.u w.T w.W w.H → pos w.u w.H w.W → pos w.T w.H w.W → False :=
  fun x0 x1 x2 => meet.ban (meet.flip (meet.symm x0)) (cyc x1) (cyc x2)

lemma d177 (w : Witness) : meet w.u w.T w.W w.H → pos w.O w.u w.W → pos w.O w.u w.H → pos w.O w.T w.W → pos w.O w.T w.H → False :=
  fun x0 x1 x2 x3 x4 => meet.ban' x0 x1 x2 x3 x4

lemma d178 (w : Witness) : meet w.u w.T w.W w.H → pos w.U w.u w.W → pos w.U w.u w.H → pos w.T w.W w.U → pos w.T w.H w.U → False :=
  fun x0 x1 x2 x3 x4 => meet.ban' x0 x1 x2 (cy2 x3) (cy2 x4)

lemma d179 (w : Witness) : ¬ meet w.O w.u w.W w.H → ¬ meet w.u w.T w.W w.H → False :=
  fun x0 x1 => (Or.elim w.m9 x0 (fun e => (x1 e)))

lemma d180 (w : Witness) : meet w.T w.e w.W w.H → pos w.T w.e w.W → pos w.T w.e w.H → False :=
  fun x0 x1 x2 => meet.ban x0 x1 x2

lemma d181 (w : Witness) : meet w.T w.e w.W w.H → pos w.T w.W w.e → pos w.T w.H w.e → False :=
  fun x0 x1 x2 => meet.ban (meet.flip x0) (cy2 x1) (cy2 x2)

lemma d182 (w : Witness) : meet w.T w.e w.W w.H → pos w.T w.W w.H → pos w.e w.W w.H → False :=
  fun x0 x1 x2 => meet.ban (meet.symm x0) (cyc x1) (cyc x2)

lemma d183 (w : Witness) : meet w.T w.e w.W w.H → pos w.T w.H w.W → pos w.e w.H w.W → False :=
  fun x0 x1 x2 => meet.ban (meet.flip (meet.symm x0)) (cyc x1) (cyc x2)

lemma d184 (w : Witness) : meet w.T w.e w.W w.H → pos w.O w.T w.W → pos w.O w.T w.H → pos w.O w.e w.W → pos w.O w.e w.H → False :=
  fun x0 x1 x2 x3 x4 => meet.ban' x0 x1 x2 x3 x4

lemma d185 (w : Witness) : meet w.T w.e w.W w.H → pos w.O w.W w.T → pos w.O w.W w.e → pos w.O w.H w.T → pos w.O w.H w.e → False :=
  fun x0 x1 x2 x3 x4 => meet.ban' (meet.symm x0) x1 x2 x3 x4

lemma d186 (w : Witness) : ¬ meet w.T w.e w.W w.H → False :=
  fun x0 => (x0 w.m10)

lemma d187 (w : Witness) : meet w.O w.U w.W w.h → pos w.O w.U w.W → pos w.O w.U w.h → False :=
  fun x0 x1 x2 => meet.ban x0 x1 x2

lemma d188 (w : Witness) : meet w.O w.U w.W w.h → pos w.O w.W w.U → pos w.O w.h w.U → False :=
  fun x0 x1 x2 => meet.ban (meet.flip x0) (cy2 x1) (cy2 x2)

lemma d189 (w : Witness) : meet w.O w.U w.W w.h → pos w.O w.W w.h → pos w.U w.W w.h → False :=
  fun x0 x1 x2 => meet.ban (meet.symm x0) (cyc x1) (cyc x2)

lemma d190 (w : Witness) : meet w.O w.U w.W w.h → pos w.O w.h w.W → pos w.U w.h w.W → False :=
  fun x0 x1 x2 => meet.ban (meet.flip (meet.symm x0)) (cyc x1) (cyc x2)

lemma d191 (w : Witness) : meet w.U w.T w.W w.h → pos w.T w.U w.W → pos w.T w.U w.h → False :=
  fun x0 x1 x2 => meet.ban (meet.flip x0) x1 x2

lemma d192 (w : Witness) : meet w.U w.T w.W w.h → pos w.U w.W w.h → pos w.T w.W w.h → False :=
  fun x0 x1 x2 => meet.ban (meet.symm x0) (cyc x1) (cyc x2)

lemma d193 (w : Witness) : meet w.U w.T w.W w.h → pos w.U w.h w.W → pos w.T w.h w.W → False :=
  fun x0 x1 x2 => meet.ban (meet.flip (meet.symm x0)) (cyc x1) (cyc x2)

lemma d194 (w : Witness) : meet w.U w.T w.W w.h → pos w.O w.U w.W → pos w.O w.U w.h → pos w.O w.T w.W → pos w.O w.T w.h → False :=
  fun x0 x1 x2 x3 x4 => meet.ban' x0 x1 x2 x3 x4

lemma d195 (w : Witness) : meet w.U w.T w.W w.h → pos w.O w.W w.U → pos w.O w.W w.T → pos w.O w.h w.U → pos w.O w.h w.T → False :=
  fun x0 x1 x2 x3 x4 => meet.ban' (meet.symm x0) x1 x2 x3 x4

lemma d196 (w : Witness) : ¬ meet w.O w.U w.W w.h → ¬ meet w.U w.T w.W w.h → False :=
  fun x0 x1 => (Or.elim w.m11 x0 (fun e => (x1 e)))

lemma d197 (w : Witness) : meet w.T w.E w.W w.h → pos w.T w.E w.W → pos w.T w.E w.h → False :=
  fun x0 x1 x2 => meet.ban x0 x1 x2

lemma d198 (w : Witness) : meet w.T w.E w.W w.h → pos w.T w.W w.E → pos w.T w.h w.E → False :=
  fun x0 x1 x2 => meet.ban (meet.flip x0) (cy2 x1) (cy2 x2)

lemma d199 (w : Witness) : meet w.T w.E w.W w.h → pos w.T w.W w.h → pos w.E w.W w.h → False :=
  fun x0 x1 x2 => meet.ban (meet.symm x0) (cyc x1) (cyc x2)

lemma d200 (w : Witness) : meet w.T w.E w.W w.h → pos w.T w.h w.W → pos w.E w.h w.W → False :=
  fun x0 x1 x2 => meet.ban (meet.flip (meet.symm x0)) (cyc x1) (cyc x2)

lemma d201 (w : Witness) : meet w.T w.E w.W w.h → pos w.O w.W w.T → pos w.O w.W w.E → pos w.O w.h w.T → pos w.O w.h w.E → False :=
  fun x0 x1 x2 x3 x4 => meet.ban' (meet.symm x0) x1 x2 x3 x4

lemma d202 (w : Witness) : ¬ meet w.T w.E w.W w.h → False :=
  fun x0 => (x0 w.m12)

lemma d203 (w : Witness) : pos w.O w.u w.U → ¬ pos w.T w.u w.U → ¬ pos w.O w.u w.T → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.O w.T w.U w.u)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d204 (w : Witness) : pos w.O w.U w.u → ¬ pos w.T w.U w.u → ¬ pos w.O w.T w.u → ¬ pos w.O w.U w.T → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.O w.T w.U w.u)) (an x0) (al x2) (al x3) (al x1)

lemma d205 (w : Witness) : pos w.O w.W w.U → ¬ pos w.T w.W w.U → ¬ pos w.O w.W w.T → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.O w.T w.U w.W)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d206 (w : Witness) : pos w.O w.U w.T → ¬ pos w.T w.W w.U → ¬ pos w.O w.U w.W → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.O w.T w.U w.W)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d207 (w : Witness) : pos w.O w.U w.W → ¬ pos w.T w.U w.W → ¬ pos w.O w.T w.W → ¬ pos w.O w.U w.T → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.O w.T w.U w.W)) (an x0) (al x2) (al x3) (al x1)

lemma d208 (w : Witness) : pos w.O w.T w.U → ¬ pos w.T w.U w.W → ¬ pos w.O w.W w.U → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.T w.U w.W)))) (an x0) (al x1) (al x2) (al x3)

lemma d209 (w : Witness) : pos w.O w.H w.U → ¬ pos w.T w.H w.U → ¬ pos w.O w.H w.T → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.O w.T w.U w.H)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d210 (w : Witness) : pos w.O w.U w.H → ¬ pos w.T w.U w.H → ¬ pos w.O w.T w.H → ¬ pos w.O w.U w.T → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.O w.T w.U w.H)) (an x0) (al x2) (al x3) (al x1)

lemma d211 (w : Witness) : pos w.O w.T w.h → ¬ pos w.T w.h w.U → ¬ pos w.O w.U w.h → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (affine w.O w.T w.U w.h))) (ap x0) (ag x3) (ag x1) (ag x2)

lemma d212 (w : Witness) : pos w.O w.T w.U → ¬ pos w.T w.U w.h → ¬ pos w.O w.h w.U → ¬ pos w.O w.T w.h → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.T w.U w.h)))) (an x0) (al x1) (al x2) (al x3)

lemma d213 (w : Witness) : pos w.O w.W w.u → ¬ pos w.T w.W w.u → ¬ pos w.O w.W w.T → ¬ pos w.O w.T w.u → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.O w.T w.u w.W)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d214 (w : Witness) : pos w.O w.u w.T → ¬ pos w.T w.W w.u → ¬ pos w.O w.u w.W → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.O w.T w.u w.W)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d215 (w : Witness) : pos w.O w.u w.W → ¬ pos w.T w.u w.W → ¬ pos w.O w.T w.W → ¬ pos w.O w.u w.T → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.O w.T w.u w.W)) (an x0) (al x2) (al x3) (al x1)

lemma d216 (w : Witness) : pos w.O w.T w.u → ¬ pos w.T w.u w.W → ¬ pos w.O w.W w.u → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.T w.u w.W)))) (an x0) (al x1) (al x2) (al x3)

lemma d217 (w : Witness) : pos w.O w.u w.T → ¬ pos w.T w.H w.u → ¬ pos w.O w.u w.H → ¬ pos w.O w.H w.T → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.O w.T w.u w.H)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d218 (w : Witness) : pos w.O w.h w.u → ¬ pos w.T w.h w.u → ¬ pos w.O w.h w.T → ¬ pos w.O w.T w.u → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.O w.T w.u w.h)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d219 (w : Witness) : pos w.O w.W w.E → ¬ pos w.T w.W w.E → ¬ pos w.O w.W w.T → ¬ pos w.O w.T w.E → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.O w.T w.E w.W)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d220 (w : Witness) : pos w.O w.E w.T → ¬ pos w.T w.W w.E → ¬ pos w.O w.E w.W → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.O w.T w.E w.W)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d221 (w : Witness) : pos w.O w.T w.E → ¬ pos w.T w.E w.W → ¬ pos w.O w.W w.E → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.T w.E w.W)))) (an x0) (al x1) (al x2) (al x3)

lemma d222 (w : Witness) : pos w.O w.E w.H → ¬ pos w.T w.E w.H → ¬ pos w.O w.T w.H → ¬ pos w.O w.E w.T → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.O w.T w.E w.H)) (an x0) (al x2) (al x3) (al x1)

lemma d223 (w : Witness) : pos w.O w.T w.E → ¬ pos w.T w.E w.h → ¬ pos w.O w.h w.E → ¬ pos w.O w.T w.h → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.T w.E w.h)))) (an x0) (al x1) (al x2) (al x3)

lemma d224 (w : Witness) : pos w.O w.e w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.e w.W → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.O w.T w.e w.W)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d225 (w : Witness) : pos w.O w.T w.e → ¬ pos w.T w.e w.W → ¬ pos w.O w.W w.e → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.T w.e w.W)))) (an x0) (al x1) (al x2) (al x3)

lemma d226 (w : Witness) : pos w.O w.T w.H → ¬ pos w.T w.H w.e → ¬ pos w.O w.e w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (affine w.O w.T w.e w.H))) (ap x0) (ag x3) (ag x1) (ag x2)

lemma d227 (w : Witness) : pos w.O w.H w.T → ¬ pos w.T w.e w.H → ¬ pos w.O w.H w.e → ¬ pos w.O w.e w.T → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (affine w.O w.T w.e w.H))) (an x0) (al x3) (al x1) (al x2)

lemma d228 (w : Witness) : pos w.O w.H w.W → ¬ pos w.T w.H w.W → ¬ pos w.O w.H w.T → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.O w.T w.W w.H)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d229 (w : Witness) : pos w.O w.W w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.H → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.O w.T w.W w.H)) (an x0) (al x2) (al x3) (al x1)

lemma d230 (w : Witness) : pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.O w.T w.H → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.T w.W w.H)))) (an x0) (al x1) (al x2) (al x3)

lemma d231 (w : Witness) : pos w.O w.h w.W → ¬ pos w.T w.h w.W → ¬ pos w.O w.h w.T → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.O w.T w.W w.h)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d232 (w : Witness) : pos w.O w.T w.h → ¬ pos w.T w.h w.W → ¬ pos w.O w.W w.h → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (affine w.O w.T w.W w.h))) (ap x0) (ag x3) (ag x1) (ag x2)

lemma d233 (w : Witness) : pos w.O w.W w.T → ¬ pos w.T w.h w.W → ¬ pos w.O w.W w.h → ¬ pos w.O w.h w.T → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.O w.T w.W w.h)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d234 (w : Witness) : pos w.O w.T w.W → ¬ pos w.T w.W w.h → ¬ pos w.O w.h w.W → ¬ pos w.O w.T w.h → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.T w.W w.h)))) (an x0) (al x1) (al x2) (al x3)

lemma d235 (w : Witness) : pos w.O w.W w.u → ¬ pos w.u w.H w.W → ¬ pos w.O w.W w.H → ¬ pos w.O w.H w.u → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.O w.u w.W w.H)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d236 (w : Witness) : pos w.O w.u w.W → ¬ pos w.u w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.O w.u w.H → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.O w.u w.W w.H)))) (an x0) (al x1) (al x2) (al x3)

lemma d237 (w : Witness) : pos w.U w.u w.W → ¬ pos w.T w.u w.W → ¬ pos w.T w.W w.U → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.U w.u w.W) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d238 (w : Witness) : pos w.U w.W w.u → ¬ pos w.T w.W w.u → ¬ pos w.T w.U w.W → ¬ pos w.T w.u w.U → False :=
  fun x0 x1 x2 x3 => n4 (affine w.T w.U w.u w.W) (an x0) (al x1) (al x2) (al x3)

lemma d239 (w : Witness) : pos w.T w.W w.U → ¬ pos w.U w.u w.W → ¬ pos w.T w.W w.u → ¬ pos w.T w.u w.U → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (affine w.T w.U w.u w.W))) (an x0) (al x3) (al x1) (al x2)

lemma d240 (w : Witness) : pos w.T w.H w.U → ¬ pos w.U w.u w.H → ¬ pos w.T w.H w.u → ¬ pos w.T w.u w.U → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (affine w.T w.U w.u w.H))) (an x0) (al x3) (al x1) (al x2)

lemma d241 (w : Witness) : pos w.U w.u w.h → ¬ pos w.T w.u w.h → ¬ pos w.T w.h w.U → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.U w.u w.h) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d242 (w : Witness) : pos w.U w.e w.W → ¬ pos w.T w.e w.W → ¬ pos w.T w.W w.U → ¬ pos w.T w.U w.e → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.U w.e w.W) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d243 (w : Witness) : pos w.U w.W w.e → ¬ pos w.T w.W w.e → ¬ pos w.T w.U w.W → ¬ pos w.T w.e w.U → False :=
  fun x0 x1 x2 x3 => n4 (affine w.T w.U w.e w.W) (an x0) (al x1) (al x2) (al x3)

lemma d244 (w : Witness) : pos w.U w.e w.h → ¬ pos w.T w.e w.h → ¬ pos w.T w.h w.U → ¬ pos w.T w.U w.e → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.U w.e w.h) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d245 (w : Witness) : pos w.U w.W w.H → ¬ pos w.T w.W w.H → ¬ pos w.T w.H w.U → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.U w.W w.H) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d246 (w : Witness) : pos w.U w.H w.W → ¬ pos w.T w.H w.W → ¬ pos w.T w.U w.H → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 => n4 (affine w.T w.U w.W w.H) (an x0) (al x1) (al x2) (al x3)

lemma d247 (w : Witness) : pos w.T w.W w.U → ¬ pos w.U w.h w.W → ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.U → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.T w.U w.W w.h)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d248 (w : Witness) : pos w.T w.W w.h → ¬ pos w.U w.W w.h → ¬ pos w.T w.U w.h → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.T w.U w.W w.h)) (an x0) (al x2) (al x3) (al x1)

lemma d249 (w : Witness) : pos w.T w.U w.W → ¬ pos w.U w.W w.h → ¬ pos w.T w.h w.W → ¬ pos w.T w.U w.h → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.T w.U w.W w.h)))) (an x0) (al x1) (al x2) (al x3)

lemma d250 (w : Witness) : pos w.u w.W w.H → ¬ pos w.T w.W w.H → ¬ pos w.T w.H w.u → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.u w.W w.H) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d251 (w : Witness) : pos w.T w.W w.u → ¬ pos w.u w.H w.W → ¬ pos w.T w.W w.H → ¬ pos w.T w.H w.u → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.T w.u w.W w.H)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d252 (w : Witness) : pos w.u w.H w.W → ¬ pos w.T w.H w.W → ¬ pos w.T w.u w.H → ¬ pos w.T w.W w.u → False :=
  fun x0 x1 x2 x3 => n4 (affine w.T w.u w.W w.H) (an x0) (al x1) (al x2) (al x3)

lemma d253 (w : Witness) : pos w.T w.H w.u → ¬ pos w.u w.W w.H → ¬ pos w.T w.H w.W → ¬ pos w.T w.W w.u → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (affine w.T w.u w.W w.H))) (an x0) (al x3) (al x1) (al x2)

lemma d254 (w : Witness) : pos w.T w.u w.W → ¬ pos w.u w.W w.H → ¬ pos w.T w.H w.W → ¬ pos w.T w.u w.H → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (c4 (affine w.T w.u w.W w.H)))) (an x0) (al x1) (al x2) (al x3)

lemma d255 (w : Witness) : pos w.u w.W w.h → ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.u → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.u w.W w.h) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d256 (w : Witness) : pos w.u w.h w.W → ¬ pos w.T w.h w.W → ¬ pos w.T w.u w.h → ¬ pos w.T w.W w.u → False :=
  fun x0 x1 x2 x3 => n4 (affine w.T w.u w.W w.h) (an x0) (al x1) (al x2) (al x3)

lemma d257 (w : Witness) : pos w.E w.W w.H → ¬ pos w.T w.W w.H → ¬ pos w.T w.H w.E → ¬ pos w.T w.E w.W → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.E w.W w.H) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d258 (w : Witness) : pos w.E w.H w.W → ¬ pos w.T w.H w.W → ¬ pos w.T w.E w.H → ¬ pos w.T w.W w.E → False :=
  fun x0 x1 x2 x3 => n4 (affine w.T w.E w.W w.H) (an x0) (al x1) (al x2) (al x3)

lemma d259 (w : Witness) : pos w.T w.h w.W → ¬ pos w.E w.h w.W → ¬ pos w.T w.h w.E → ¬ pos w.T w.E w.W → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.T w.E w.W w.h)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d260 (w : Witness) : pos w.T w.E w.h → ¬ pos w.E w.h w.W → ¬ pos w.T w.W w.h → ¬ pos w.T w.E w.W → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (affine w.T w.E w.W w.h))) (ap x0) (ag x3) (ag x1) (ag x2)

lemma d261 (w : Witness) : pos w.T w.W w.h → ¬ pos w.E w.W w.h → ¬ pos w.T w.E w.h → ¬ pos w.T w.W w.E → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.T w.E w.W w.h)) (an x0) (al x2) (al x3) (al x1)

lemma d262 (w : Witness) : pos w.T w.h w.E → ¬ pos w.E w.W w.h → ¬ pos w.T w.h w.W → ¬ pos w.T w.W w.E → False :=
  fun x0 x1 x2 x3 => n4 (c4 (c4 (affine w.T w.E w.W w.h))) (an x0) (al x3) (al x1) (al x2)

lemma d263 (w : Witness) : pos w.T w.H w.W → ¬ pos w.e w.H w.W → ¬ pos w.T w.H w.e → ¬ pos w.T w.e w.W → False :=
  fun x0 x1 x2 x3 => p4 (c4 (affine w.T w.e w.W w.H)) (ap x0) (ag x2) (ag x3) (ag x1)

lemma d264 (w : Witness) : pos w.T w.W w.H → ¬ pos w.e w.W w.H → ¬ pos w.T w.e w.H → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 => n4 (c4 (affine w.T w.e w.W w.H)) (an x0) (al x2) (al x3) (al x1)

lemma d265 (w : Witness) : pos w.e w.W w.h → ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.e → ¬ pos w.T w.e w.W → False :=
  fun x0 x1 x2 x3 => p4 (affine w.T w.e w.W w.h) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d266 (w : Witness) : pos w.T w.W w.e → ¬ pos w.e w.h w.W → ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.e → False :=
  fun x0 x1 x2 x3 => p4 (c4 (c4 (c4 (affine w.T w.e w.W w.h)))) (ap x0) (ag x1) (ag x2) (ag x3)

lemma d267 (w : Witness) : pos w.e w.h w.W → ¬ pos w.T w.h w.W → ¬ pos w.T w.e w.h → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 => n4 (affine w.T w.e w.W w.h) (an x0) (al x1) (al x2) (al x3)

lemma d268 (w : Witness) : pos w.O w.T w.E → pos w.O w.U w.W → ¬ pos w.O w.T w.W → ¬ pos w.O w.E w.U → ¬ pos w.O w.T w.U → ¬ pos w.O w.W w.E → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.O w.T w.U w.E w.W)) (pn (ap x0) (an x1)) (lg (al x2) (ag x3)) (lg (al x4) (ag x5))

lemma d269 (w : Witness) : pos w.O w.T w.E → pos w.O w.W w.U → ¬ pos w.O w.W w.T → ¬ pos w.O w.E w.U → ¬ pos w.O w.T w.U → ¬ pos w.O w.E w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.O w.T w.U w.E w.W)) (pp (ap x0) (ap x1)) (gg (ag x2) (ag x3)) (ll (al x4) (al x5))

lemma d270 (w : Witness) : pos w.O w.T w.U → pos w.O w.H w.E → ¬ pos w.O w.T w.E → ¬ pos w.O w.U w.H → ¬ pos w.O w.H w.T → ¬ pos w.O w.U w.E → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.O w.T w.U w.E w.H) (pn (ap x0) (an x1)) (lg (al x2) (ag x3)) (gl (ag x4) (al x5))

lemma d271 (w : Witness) : pos w.O w.U w.T → pos w.O w.E w.H → ¬ pos w.O w.E w.T → ¬ pos w.O w.H w.U → ¬ pos w.O w.T w.H → ¬ pos w.O w.E w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.O w.T w.U w.E w.H) (np (an x0) (ap x1)) (gl (ag x2) (al x3)) (lg (al x4) (ag x5))

lemma d272 (w : Witness) : pos w.O w.T w.W → pos w.O w.U w.H → ¬ pos w.O w.T w.H → ¬ pos w.O w.W w.U → ¬ pos w.O w.U w.T → ¬ pos w.O w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.O w.T w.U w.W w.H)) (pn (ap x0) (an x1)) (lg (al x2) (ag x3)) (gl (ag x4) (al x5))

lemma d273 (w : Witness) : pos w.O w.T w.W → pos w.O w.U w.h → ¬ pos w.O w.h w.T → ¬ pos w.O w.U w.W → ¬ pos w.O w.T w.U → ¬ pos w.O w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.O w.T w.U w.W w.h)) (pn (ap x0) (an x1)) (gl (ag x2) (al x3)) (lg (al x4) (ag x5))

lemma d274 (w : Witness) : pos w.O w.T w.h → pos w.O w.U w.W → ¬ pos w.O w.T w.U → ¬ pos w.O w.W w.h → ¬ pos w.O w.W w.T → ¬ pos w.O w.U w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.O w.T w.U w.W w.h))) (pp (ap x0) (ap x1)) (ll (al x2) (al x3)) (gg (ag x4) (ag x5))

lemma d275 (w : Witness) : pos w.O w.u w.T → pos w.O w.e w.W → ¬ pos w.O w.e w.T → ¬ pos w.O w.W w.u → ¬ pos w.O w.T w.W → ¬ pos w.O w.e w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.O w.T w.u w.e w.W) (np (an x0) (ap x1)) (gl (ag x2) (al x3)) (lg (al x4) (ag x5))

lemma d276 (w : Witness) : pos w.O w.T w.e → pos w.O w.W w.u → ¬ pos w.O w.W w.T → ¬ pos w.O w.e w.u → ¬ pos w.O w.T w.u → ¬ pos w.O w.e w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.O w.T w.u w.e w.W)) (pp (ap x0) (ap x1)) (gg (ag x2) (ag x3)) (ll (al x4) (al x5))

lemma d277 (w : Witness) : pos w.O w.T w.e → pos w.O w.u w.h → ¬ pos w.O w.T w.h → ¬ pos w.O w.e w.u → ¬ pos w.O w.T w.u → ¬ pos w.O w.h w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.O w.T w.u w.e w.h)) (pn (ap x0) (an x1)) (lg (al x2) (ag x3)) (lg (al x4) (ag x5))

lemma d278 (w : Witness) : pos w.O w.e w.T → pos w.O w.h w.u → ¬ pos w.O w.h w.T → ¬ pos w.O w.u w.e → ¬ pos w.O w.u w.T → ¬ pos w.O w.e w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.O w.T w.u w.e w.h)) (np (an x0) (ap x1)) (gl (ag x2) (al x3)) (gl (ag x4) (al x5))

lemma d279 (w : Witness) : pos w.O w.T w.W → pos w.O w.u w.h → ¬ pos w.O w.T w.h → ¬ pos w.O w.W w.u → ¬ pos w.O w.u w.T → ¬ pos w.O w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.O w.T w.u w.W w.h)) (pn (ap x0) (an x1)) (lg (al x2) (ag x3)) (gl (ag x4) (al x5))

lemma d280 (w : Witness) : pos w.O w.W w.T → pos w.O w.h w.u → ¬ pos w.O w.h w.T → ¬ pos w.O w.u w.W → ¬ pos w.O w.T w.u → ¬ pos w.O w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.O w.T w.u w.W w.h)) (np (an x0) (ap x1)) (gl (ag x2) (al x3)) (lg (al x4) (ag x5))

lemma d281 (w : Witness) : pos w.O w.h w.T → pos w.O w.W w.E → ¬ pos w.O w.T w.E → ¬ pos w.O w.W w.h → ¬ pos w.O w.T w.W → ¬ pos w.O w.h w.E → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.O w.T w.E w.W w.h))) (nn (an x0) (an x1)) (ll (al x2) (al x3)) (ll (al x4) (al x5))

lemma d282 (w : Witness) : pos w.O w.U w.H → pos w.O w.u w.W → ¬ pos w.O w.U w.u → ¬ pos w.O w.W w.H → ¬ pos w.O w.W w.U → ¬ pos w.O w.u w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.O w.U w.u w.W w.H))) (pp (ap x0) (ap x1)) (ll (al x2) (al x3)) (gg (ag x4) (ag x5))

lemma d283 (w : Witness) : pos w.O w.H w.U → pos w.O w.W w.u → ¬ pos w.O w.u w.U → ¬ pos w.O w.H w.W → ¬ pos w.O w.U w.W → ¬ pos w.O w.H w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.O w.U w.u w.W w.H))) (nn (an x0) (an x1)) (gg (ag x2) (ag x3)) (ll (al x4) (al x5))

lemma d284 (w : Witness) : pos w.O w.W w.U → pos w.O w.h w.u → ¬ pos w.O w.h w.U → ¬ pos w.O w.u w.W → ¬ pos w.O w.U w.u → ¬ pos w.O w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.O w.U w.u w.W w.h)) (np (an x0) (ap x1)) (gl (ag x2) (al x3)) (lg (al x4) (ag x5))

lemma d285 (w : Witness) : pos w.O w.T w.U → pos w.T w.u w.E → ¬ pos w.O w.T w.u → ¬ pos w.T w.E w.U → ¬ pos w.O w.T w.E → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.T w.O w.U w.u w.E) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d286 (w : Witness) : pos w.O w.T w.u → pos w.T w.U w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.u w.U → ¬ pos w.O w.T w.U → ¬ pos w.T w.e w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.u w.e)) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d287 (w : Witness) : pos w.O w.T w.e → pos w.T w.U w.u → ¬ pos w.O w.U w.T → ¬ pos w.T w.e w.u → ¬ pos w.O w.T w.u → ¬ pos w.T w.e w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.O w.U w.u w.e))) (np (an (cyc x0)) (ap x1)) (lg (al (ncy2 x2)) (ag x3)) (gl (ag (ncy x4)) (al x5))

lemma d288 (w : Witness) : pos w.O w.U w.T → pos w.T w.u w.W → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.U → ¬ pos w.O w.W w.T → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.U w.u w.W) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (ll (al (ncy2 x4)) (al x5))

lemma d289 (w : Witness) : pos w.O w.U w.T → pos w.T w.u w.W → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.u w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.U w.u w.W) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d290 (w : Witness) : pos w.O w.T w.U → pos w.T w.u w.W → ¬ pos w.O w.T w.u → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.T w.O w.U w.u w.W) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d291 (w : Witness) : pos w.O w.u w.T → pos w.T w.W w.U → ¬ pos w.O w.W w.T → ¬ pos w.T w.U w.u → ¬ pos w.O w.U w.T → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.u w.W)) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (ll (al (ncy2 x4)) (al x5))

lemma d292 (w : Witness) : pos w.O w.u w.T → pos w.T w.U w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.u w.U → ¬ pos w.O w.U w.T → ¬ pos w.T w.W w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.U w.u w.W)) (pn (ap (cy2 x0)) (an x1)) (lg (al (ncy2 x2)) (ag x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d293 (w : Witness) : pos w.O w.u w.T → pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.u w.U → ¬ pos w.O w.U w.T → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.u w.W)) (pp (ap (cy2 x0)) (ap x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d294 (w : Witness) : pos w.O w.T w.u → pos w.T w.U w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.U w.u → ¬ pos w.O w.T w.U → ¬ pos w.T w.W w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.u w.W)) (nn (an (cyc x0)) (an x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d295 (w : Witness) : pos w.O w.W w.T → pos w.T w.U w.u → ¬ pos w.O w.U w.T → ¬ pos w.T w.u w.W → ¬ pos w.O w.T w.u → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.O w.U w.u w.W))) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d296 (w : Witness) : pos w.O w.W w.T → pos w.T w.U w.u → ¬ pos w.O w.T w.U → ¬ pos w.T w.W w.u → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.O w.U w.u w.W))) (pp (ap (cy2 x0)) (ap x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d297 (w : Witness) : pos w.O w.W w.T → pos w.T w.u w.U → ¬ pos w.O w.T w.U → ¬ pos w.T w.u w.W → ¬ pos w.O w.u w.T → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.O w.U w.u w.W))) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d298 (w : Witness) : pos w.O w.T w.W → pos w.T w.U w.u → ¬ pos w.O w.U w.T → ¬ pos w.T w.W w.u → ¬ pos w.O w.T w.u → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.O w.U w.u w.W))) (np (an (cyc x0)) (ap x1)) (lg (al (ncy2 x2)) (ag x3)) (gl (ag (ncy x4)) (al x5))

lemma d299 (w : Witness) : pos w.O w.u w.T → pos w.T w.U w.H → ¬ pos w.O w.T w.H → ¬ pos w.T w.U w.u → ¬ pos w.O w.U w.T → ¬ pos w.T w.H w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.U w.u w.H)) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d300 (w : Witness) : pos w.O w.U w.T → pos w.T w.u w.h → ¬ pos w.O w.u w.T → ¬ pos w.T w.h w.U → ¬ pos w.O w.T w.h → ¬ pos w.T w.u w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.U w.u w.h) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d301 (w : Witness) : pos w.O w.T w.U → pos w.T w.u w.h → ¬ pos w.O w.T w.u → ¬ pos w.T w.h w.U → ¬ pos w.O w.T w.h → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.T w.O w.U w.u w.h) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d302 (w : Witness) : pos w.O w.U w.T → pos w.T w.E w.H → ¬ pos w.O w.E w.T → ¬ pos w.T w.H w.U → ¬ pos w.O w.T w.H → ¬ pos w.T w.E w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.U w.E w.H) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d303 (w : Witness) : pos w.O w.e w.T → pos w.T w.W w.U → ¬ pos w.O w.W w.T → ¬ pos w.T w.U w.e → ¬ pos w.O w.T w.U → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.e w.W)) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d304 (w : Witness) : pos w.O w.e w.T → pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.e w.U → ¬ pos w.O w.T w.U → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.e w.W)) (pp (ap (cy2 x0)) (ap x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d305 (w : Witness) : pos w.O w.e w.T → pos w.T w.U w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.e → ¬ pos w.O w.T w.U → ¬ pos w.T w.e w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.U w.e w.W)) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d306 (w : Witness) : pos w.O w.W w.T → pos w.T w.H w.U → ¬ pos w.O w.H w.T → ¬ pos w.T w.U w.W → ¬ pos w.O w.U w.T → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.W w.H)) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (ll (al (ncy2 x4)) (al x5))

lemma d307 (w : Witness) : pos w.O w.T w.W → pos w.T w.U w.H → ¬ pos w.O w.T w.H → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.U → ¬ pos w.T w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.W w.H)) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d308 (w : Witness) : pos w.O w.T w.W → pos w.T w.H w.U → ¬ pos w.O w.T w.H → ¬ pos w.T w.U w.W → ¬ pos w.O w.T w.U → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.U w.W w.H)) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d309 (w : Witness) : pos w.O w.H w.T → pos w.T w.W w.U → ¬ pos w.O w.T w.U → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.W → ¬ pos w.T w.H w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.O w.U w.W w.H))) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d310 (w : Witness) : pos w.O w.U w.T → pos w.T w.W w.h → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.h → ¬ pos w.O w.T w.h → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.U w.W w.h) (pp (ap (cy2 x0)) (ap x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d311 (w : Witness) : pos w.O w.W w.T → pos w.T w.h w.U → ¬ pos w.O w.h w.T → ¬ pos w.T w.U w.W → ¬ pos w.O w.T w.U → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.U w.W w.h)) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d312 (w : Witness) : pos w.O w.T w.W → pos w.T w.h w.U → ¬ pos w.O w.h w.T → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.U → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.U w.W w.h)) (np (an (cyc x0)) (ap x1)) (lg (al (ncy2 x2)) (ag x3)) (gl (ag (ncy x4)) (al x5))

lemma d313 (w : Witness) : pos w.O w.h w.T → pos w.T w.U w.W → ¬ pos w.O w.U w.T → ¬ pos w.T w.W w.h → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.O w.U w.W w.h))) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d314 (w : Witness) : pos w.O w.h w.T → pos w.T w.W w.U → ¬ pos w.O w.T w.U → ¬ pos w.T w.W w.h → ¬ pos w.O w.T w.W → ¬ pos w.T w.h w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.O w.U w.W w.h))) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d315 (w : Witness) : pos w.O w.T w.h → pos w.T w.U w.W → ¬ pos w.O w.U w.T → ¬ pos w.T w.h w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.U w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.O w.U w.W w.h))) (np (an (cyc x0)) (ap x1)) (lg (al (ncy2 x2)) (ag x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d316 (w : Witness) : pos w.O w.T w.h → pos w.T w.W w.U → ¬ pos w.O w.T w.U → ¬ pos w.T w.h w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.h w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.O w.U w.W w.h))) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d317 (w : Witness) : pos w.O w.u w.T → pos w.T w.W w.E → ¬ pos w.O w.T w.E → ¬ pos w.T w.W w.u → ¬ pos w.O w.T w.W → ¬ pos w.T w.u w.E → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.T w.O w.u w.E w.W) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d318 (w : Witness) : pos w.O w.T w.u → pos w.T w.W w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.u w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.u w.e w.W) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d319 (w : Witness) : pos w.O w.T w.u → pos w.T w.e w.W → ¬ pos w.O w.T w.e → ¬ pos w.T w.W w.u → ¬ pos w.O w.W w.T → ¬ pos w.T w.e w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.T w.O w.u w.e w.W) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d320 (w : Witness) : pos w.O w.T w.u → pos w.T w.W w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.u w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.e w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.u w.e w.W) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d321 (w : Witness) : pos w.O w.e w.T → pos w.T w.u w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.e w.u → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.u w.e w.W)) (pn (ap (cy2 x0)) (an x1)) (lg (al (ncy2 x2)) (ag x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d322 (w : Witness) : pos w.O w.e w.T → pos w.T w.u w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.u w.e → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.u w.e w.W)) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d323 (w : Witness) : pos w.O w.T w.W → pos w.T w.H w.u → ¬ pos w.O w.H w.T → ¬ pos w.T w.W w.u → ¬ pos w.O w.T w.u → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.u w.W w.H)) (np (an (cyc x0)) (ap x1)) (lg (al (ncy2 x2)) (ag x3)) (gl (ag (ncy x4)) (al x5))

lemma d324 (w : Witness) : pos w.O w.T w.H → pos w.T w.W w.u → ¬ pos w.O w.T w.u → ¬ pos w.T w.H w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.H w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.O w.u w.W w.H))) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d325 (w : Witness) : pos w.O w.W w.T → pos w.T w.h w.u → ¬ pos w.O w.h w.T → ¬ pos w.T w.u w.W → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.u w.W w.h)) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (ll (al (ncy2 x4)) (al x5))

lemma d326 (w : Witness) : pos w.O w.W w.T → pos w.T w.u w.h → ¬ pos w.O w.h w.T → ¬ pos w.T w.W w.u → ¬ pos w.O w.u w.T → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.u w.W w.h)) (pn (ap (cy2 x0)) (an x1)) (lg (al (ncy2 x2)) (ag x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d327 (w : Witness) : pos w.O w.W w.T → pos w.T w.h w.u → ¬ pos w.O w.h w.T → ¬ pos w.T w.u w.W → ¬ pos w.O w.T w.u → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.u w.W w.h)) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d328 (w : Witness) : pos w.O w.T w.W → pos w.T w.u w.h → ¬ pos w.O w.T w.h → ¬ pos w.T w.W w.u → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.u w.W w.h)) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d329 (w : Witness) : pos w.O w.T w.W → pos w.T w.u w.h → ¬ pos w.O w.T w.h → ¬ pos w.T w.W w.u → ¬ pos w.O w.T w.u → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.u w.W w.h)) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d330 (w : Witness) : pos w.O w.T w.W → pos w.T w.H w.E → ¬ pos w.O w.T w.H → ¬ pos w.T w.E w.W → ¬ pos w.O w.E w.T → ¬ pos w.T w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.E w.W w.H)) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d331 (w : Witness) : pos w.O w.T w.E → pos w.T w.h w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.E w.h → ¬ pos w.O w.h w.T → ¬ pos w.T w.E w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.E w.W w.h) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d332 (w : Witness) : pos w.O w.T w.E → pos w.T w.h w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.E w.h → ¬ pos w.O w.T w.h → ¬ pos w.T w.W w.E → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.T w.O w.E w.W w.h) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d333 (w : Witness) : pos w.O w.W w.T → pos w.T w.E w.h → ¬ pos w.O w.T w.h → ¬ pos w.T w.E w.W → ¬ pos w.O w.E w.T → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.E w.W w.h)) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d334 (w : Witness) : pos w.O w.T w.h → pos w.T w.E w.W → ¬ pos w.O w.T w.E → ¬ pos w.T w.W w.h → ¬ pos w.O w.W w.T → ¬ pos w.T w.E w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.O w.E w.W w.h))) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d335 (w : Witness) : pos w.O w.W w.T → pos w.T w.e w.H → ¬ pos w.O w.T w.H → ¬ pos w.T w.e w.W → ¬ pos w.O w.e w.T → ¬ pos w.T w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.e w.W w.H)) (pn (ap (cy2 x0)) (an x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d336 (w : Witness) : pos w.O w.T w.W → pos w.T w.e w.H → ¬ pos w.O w.H w.T → ¬ pos w.T w.e w.W → ¬ pos w.O w.T w.e → ¬ pos w.T w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.e w.W w.H)) (nn (an (cyc x0)) (an x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d337 (w : Witness) : pos w.O w.T w.W → pos w.T w.H w.e → ¬ pos w.O w.H w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.e w.W w.H)) (np (an (cyc x0)) (ap x1)) (lg (al (ncy2 x2)) (ag x3)) (gl (ag (ncy x4)) (al x5))

lemma d338 (w : Witness) : pos w.O w.T w.W → pos w.T w.e w.H → ¬ pos w.O w.T w.H → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.e w.W w.H)) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d339 (w : Witness) : pos w.O w.T w.W → pos w.T w.H w.e → ¬ pos w.O w.T w.H → ¬ pos w.T w.e w.W → ¬ pos w.O w.T w.e → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.e w.W w.H)) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (gl (ag (ncy x4)) (al x5))

lemma d340 (w : Witness) : pos w.O w.H w.T → pos w.T w.e w.W → ¬ pos w.O w.e w.T → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.W → ¬ pos w.T w.e w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.O w.e w.W w.H))) (pp (ap (cy2 x0)) (ap x1)) (ll (al (ncy2 x2)) (al x3)) (gg (ag (ncy x4)) (ag x5))

lemma d341 (w : Witness) : pos w.O w.T w.H → pos w.T w.W w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.H w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.H w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.O w.e w.W w.H))) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d342 (w : Witness) : pos w.O w.W w.T → pos w.T w.e w.h → ¬ pos w.O w.h w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.O w.e w.W w.h)) (pn (ap (cy2 x0)) (an x1)) (lg (al (ncy2 x2)) (ag x3)) (gl (ag (ncy x4)) (al x5))

lemma d343 (w : Witness) : pos w.O w.T w.W → pos w.T w.e w.h → ¬ pos w.O w.T w.h → ¬ pos w.T w.W w.e → ¬ pos w.O w.e w.T → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.O w.e w.W w.h)) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d344 (w : Witness) : pos w.T w.W w.U → pos w.T w.H w.u → ¬ pos w.T w.U w.H → ¬ pos w.T w.W w.u → ¬ pos w.T w.u w.U → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.U w.u w.W w.H)) (np (an x0) (ap x1)) (lg (al x2) (ag x3)) (gl (ag x4) (al x5))

lemma d345 (w : Witness) : pos w.T w.H w.U → pos w.T w.u w.W → ¬ pos w.T w.U w.u → ¬ pos w.T w.H w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.u w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.U w.u w.W w.H))) (np (an x0) (ap x1)) (lg (al x2) (ag x3)) (lg (al x4) (ag x5))

lemma d346 (w : Witness) : pos w.T w.H w.U → pos w.T w.W w.u → ¬ pos w.T w.u w.U → ¬ pos w.T w.H w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.H w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.U w.u w.W w.H))) (nn (an x0) (an x1)) (gg (ag x2) (ag x3)) (ll (al x4) (al x5))

lemma d347 (w : Witness) : pos w.T w.U w.W → pos w.T w.h w.u → ¬ pos w.T w.U w.h → ¬ pos w.T w.u w.W → ¬ pos w.T w.U w.u → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.U w.u w.W w.h)) (pp (ap x0) (ap x1)) (ll (al x2) (al x3)) (ll (al x4) (al x5))

lemma d348 (w : Witness) : pos w.T w.U w.W → pos w.T w.h w.u → ¬ pos w.T w.U w.h → ¬ pos w.T w.u w.W → ¬ pos w.T w.u w.U → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.U w.u w.W w.h)) (pp (ap x0) (ap x1)) (ll (al x2) (al x3)) (gg (ag x4) (ag x5))

lemma d349 (w : Witness) : pos w.T w.U w.W → pos w.T w.u w.h → ¬ pos w.T w.U w.h → ¬ pos w.T w.W w.u → ¬ pos w.T w.u w.U → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.U w.u w.W w.h)) (pn (ap x0) (an x1)) (lg (al x2) (ag x3)) (gl (ag x4) (al x5))

lemma d350 (w : Witness) : pos w.T w.W w.U → pos w.T w.h w.u → ¬ pos w.T w.h w.U → ¬ pos w.T w.u w.W → ¬ pos w.T w.u w.U → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.T w.U w.u w.W w.h)) (np (an x0) (ap x1)) (gl (ag x2) (al x3)) (gl (ag x4) (al x5))

lemma d351 (w : Witness) : pos w.T w.h w.U → pos w.T w.E w.W → ¬ pos w.T w.U w.E → ¬ pos w.T w.h w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.E w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.U w.E w.W w.h))) (np (an x0) (ap x1)) (lg (al x2) (ag x3)) (lg (al x4) (ag x5))

lemma d352 (w : Witness) : pos w.T w.h w.U → pos w.T w.E w.W → ¬ pos w.T w.E w.U → ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.E w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.U w.E w.W w.h))) (np (an x0) (ap x1)) (gl (ag x2) (al x3)) (lg (al x4) (ag x5))

lemma d353 (w : Witness) : pos w.T w.U w.H → pos w.T w.e w.W → ¬ pos w.T w.U w.e → ¬ pos w.T w.W w.H → ¬ pos w.T w.W w.U → ¬ pos w.T w.e w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.U w.e w.W w.H))) (pp (ap x0) (ap x1)) (ll (al x2) (al x3)) (gg (ag x4) (ag x5))

lemma d354 (w : Witness) : pos w.T w.H w.U → pos w.T w.W w.e → ¬ pos w.T w.U w.e → ¬ pos w.T w.W w.H → ¬ pos w.T w.U w.W → ¬ pos w.T w.H w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.U w.e w.W w.H))) (nn (an x0) (an x1)) (ll (al x2) (al x3)) (ll (al x4) (al x5))

lemma d355 (w : Witness) : pos w.T w.H w.U → pos w.T w.W w.e → ¬ pos w.T w.e w.U → ¬ pos w.T w.H w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.H w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.T w.U w.e w.W w.H))) (nn (an x0) (an x1)) (gg (ag x2) (ag x3)) (ll (al x4) (al x5))

lemma d356 (w : Witness) : pos w.T w.H w.u → pos w.T w.e w.W → ¬ pos w.T w.e w.u → ¬ pos w.T w.W w.H → ¬ pos w.T w.u w.W → ¬ pos w.T w.e w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.T w.u w.e w.W w.H))) (np (an x0) (ap x1)) (gl (ag x2) (al x3)) (lg (al x4) (ag x5))

lemma d357 (w : Witness) : pos w.T w.u w.W → pos w.T w.h w.e → ¬ pos w.T w.u w.h → ¬ pos w.T w.e w.W → ¬ pos w.T w.e w.u → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.T w.u w.e w.W w.h)) (pp (ap x0) (ap x1)) (ll (al x2) (al x3)) (gg (ag x4) (ag x5))

lemma d358 (w : Witness) : pos w.O w.T w.U → pos w.U w.u w.h → ¬ pos w.O w.U w.u → ¬ pos w.T w.h w.U → ¬ pos w.O w.U w.h → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.U w.O w.T w.u w.h) (pp (ap (cy2 x0)) (ap x1)) (gg (ag (ncy x2)) (ag (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy x5)))

lemma d359 (w : Witness) : pos w.T w.e w.U → pos w.U w.W w.u → ¬ pos w.T w.U w.W → ¬ pos w.U w.e w.u → ¬ pos w.T w.u w.U → ¬ pos w.U w.e w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.U w.T w.u w.e w.W)) (pp (ap (cy2 x0)) (ap x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d360 (w : Witness) : pos w.T w.u w.U → pos w.U w.h w.e → ¬ pos w.T w.e w.U → ¬ pos w.U w.u w.h → ¬ pos w.T w.U w.h → ¬ pos w.U w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.U w.T w.u w.e w.h) (pn (ap (cy2 x0)) (an x1)) (lg (al (ncy2 x2)) (ag x3)) (gl (ag (ncy x4)) (al x5))

lemma d361 (w : Witness) : pos w.T w.U w.W → pos w.U w.h w.u → ¬ pos w.T w.U w.h → ¬ pos w.U w.u w.W → ¬ pos w.T w.u w.U → ¬ pos w.U w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.U w.T w.u w.W w.h)) (np (an (cyc x0)) (ap x1)) (gl (ag (ncy x2)) (al x3)) (lg (al (ncy2 x4)) (ag x5))

lemma d362 (w : Witness) : pos w.T w.U w.W → pos w.U w.u w.h → ¬ pos w.T w.U w.h → ¬ pos w.U w.W w.u → ¬ pos w.T w.U w.u → ¬ pos w.U w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.U w.T w.u w.W w.h)) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (gg (ag (ncy x4)) (ag x5))

lemma d363 (w : Witness) : pos w.O w.u w.h → pos w.u w.W w.e → ¬ pos w.O w.u w.e → ¬ pos w.u w.h w.W → ¬ pos w.O w.W w.u → ¬ pos w.u w.h w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.u w.O w.e w.W w.h))) (nn (an (cyc x0)) (an x1)) (gg (ag (ncy x2)) (ag x3)) (ll (al (ncy2 x4)) (al x5))

lemma d364 (w : Witness) : pos w.O w.T w.W → pos w.U w.H w.W → ¬ pos w.O w.W w.U → ¬ pos w.T w.H w.W → ¬ pos w.O w.W w.H → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.W w.O w.T w.U w.H) (pp (ap (cy2 x0)) (ap (cy2 x1))) (gg (ag (ncy x2)) (ag (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy x5)))

lemma d365 (w : Witness) : pos w.O w.W w.T → pos w.U w.W w.H → ¬ pos w.O w.U w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.W w.O w.T w.U w.H) (nn (an (cyc x0)) (an (cyc x1))) (ll (al (ncy2 x2)) (al (ncy x3))) (ll (al (ncy2 x4)) (al (ncy2 x5)))

lemma d366 (w : Witness) : pos w.O w.W w.T → pos w.U w.W w.h → ¬ pos w.O w.W w.U → ¬ pos w.T w.h w.W → ¬ pos w.O w.W w.h → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.W w.O w.T w.U w.h) (nn (an (cyc x0)) (an (cyc x1))) (gg (ag (ncy x2)) (ag (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy x5)))

lemma d367 (w : Witness) : pos w.O w.T w.W → pos w.u w.H w.W → ¬ pos w.O w.u w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.W w.O w.T w.u w.H) (pp (ap (cy2 x0)) (ap (cy2 x1))) (ll (al (ncy2 x2)) (al (ncy x3))) (ll (al (ncy2 x4)) (al (ncy2 x5)))

lemma d368 (w : Witness) : pos w.O w.W w.T → pos w.u w.W w.H → ¬ pos w.O w.W w.u → ¬ pos w.T w.H w.W → ¬ pos w.O w.W w.H → ¬ pos w.T w.W w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.W w.O w.T w.u w.H) (nn (an (cyc x0)) (an (cyc x1))) (gg (ag (ncy x2)) (ag (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy x5)))

lemma d369 (w : Witness) : pos w.O w.u w.W → pos w.T w.W w.H → ¬ pos w.O w.W w.H → ¬ pos w.T w.W w.u → ¬ pos w.O w.T w.W → ¬ pos w.u w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.W w.O w.T w.u w.H)) (pp (ap (cy2 x0)) (ap (cyc x1))) (gg (ag (ncy x2)) (ag (ncy x3))) (ll (al (ncy2 x4)) (al (ncy2 x5)))

lemma d370 (w : Witness) : pos w.O w.W w.u → pos w.T w.H w.W → ¬ pos w.O w.H w.W → ¬ pos w.T w.u w.W → ¬ pos w.O w.W w.T → ¬ pos w.u w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.W w.O w.T w.u w.H)) (nn (an (cyc x0)) (an (cy2 x1))) (ll (al (ncy2 x2)) (al (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy x5)))

lemma d371 (w : Witness) : pos w.O w.H w.W → pos w.T w.u w.W → ¬ pos w.O w.T w.W → ¬ pos w.u w.H w.W → ¬ pos w.O w.W w.u → ¬ pos w.T w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.W w.O w.T w.u w.H))) (pp (ap (cy2 x0)) (ap (cy2 x1))) (ll (al (ncy2 x2)) (al (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy2 x5)))

lemma d372 (w : Witness) : pos w.O w.T w.W → pos w.u w.h w.W → ¬ pos w.O w.W w.u → ¬ pos w.T w.h w.W → ¬ pos w.O w.W w.h → ¬ pos w.T w.W w.u → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.W w.O w.T w.u w.h) (pp (ap (cy2 x0)) (ap (cy2 x1))) (gg (ag (ncy x2)) (ag (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy x5)))

lemma d373 (w : Witness) : pos w.O w.W w.T → pos w.u w.W w.h → ¬ pos w.O w.u w.W → ¬ pos w.T w.W w.h → ¬ pos w.O w.h w.W → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.W w.O w.T w.u w.h) (nn (an (cyc x0)) (an (cyc x1))) (ll (al (ncy2 x2)) (al (ncy x3))) (ll (al (ncy2 x4)) (al (ncy2 x5)))

lemma d374 (w : Witness) : pos w.O w.h w.W → pos w.T w.W w.u → ¬ pos w.O w.T w.W → ¬ pos w.u w.W w.h → ¬ pos w.O w.u w.W → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (c3 (plucker w.W w.O w.T w.u w.h))) (pn (ap (cy2 x0)) (an (cyc x1))) (lg (al (ncy2 x2)) (ag (ncy x3))) (lg (al (ncy2 x4)) (ag (ncy2 x5)))

lemma d375 (w : Witness) : pos w.O w.E w.W → pos w.T w.h w.W → ¬ pos w.O w.h w.W → ¬ pos w.T w.W w.E → ¬ pos w.O w.W w.T → ¬ pos w.E w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.W w.O w.T w.E w.h)) (pn (ap (cy2 x0)) (an (cy2 x1))) (lg (al (ncy2 x2)) (ag (ncy x3))) (gl (ag (ncy x4)) (al (ncy2 x5)))

lemma d376 (w : Witness) : pos w.O w.E w.W → pos w.T w.h w.W → ¬ pos w.O w.W w.h → ¬ pos w.T w.E w.W → ¬ pos w.O w.W w.T → ¬ pos w.E w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.W w.O w.T w.E w.h)) (pn (ap (cy2 x0)) (an (cy2 x1))) (gl (ag (ncy x2)) (al (ncy2 x3))) (gl (ag (ncy x4)) (al (ncy2 x5)))

lemma d377 (w : Witness) : pos w.O w.W w.E → pos w.T w.h w.W → ¬ pos w.O w.W w.h → ¬ pos w.T w.W w.E → ¬ pos w.O w.T w.W → ¬ pos w.E w.h w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.W w.O w.T w.E w.h)) (nn (an (cyc x0)) (an (cy2 x1))) (gg (ag (ncy x2)) (ag (ncy x3))) (ll (al (ncy2 x4)) (al (ncy2 x5)))

lemma d378 (w : Witness) : pos w.O w.W w.e → pos w.T w.H w.W → ¬ pos w.O w.H w.W → ¬ pos w.T w.e w.W → ¬ pos w.O w.T w.W → ¬ pos w.e w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.W w.O w.T w.e w.H)) (nn (an (cyc x0)) (an (cy2 x1))) (ll (al (ncy2 x2)) (al (ncy2 x3))) (ll (al (ncy2 x4)) (al (ncy2 x5)))

lemma d379 (w : Witness) : pos w.O w.W w.e → pos w.T w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.W → ¬ pos w.e w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.W w.O w.T w.e w.H)) (np (an (cyc x0)) (ap (cyc x1))) (lg (al (ncy2 x2)) (ag (ncy x3))) (lg (al (ncy2 x4)) (ag (ncy x5)))

lemma d380 (w : Witness) : pos w.O w.W w.e → pos w.T w.H w.W → ¬ pos w.O w.W w.H → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.W → ¬ pos w.e w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.W w.O w.T w.e w.H)) (nn (an (cyc x0)) (an (cy2 x1))) (gg (ag (ncy x2)) (ag (ncy x3))) (ll (al (ncy2 x4)) (al (ncy2 x5)))

lemma d381 (w : Witness) : pos w.O w.u w.W → pos w.U w.H w.W → ¬ pos w.O w.W w.H → ¬ pos w.U w.u w.W → ¬ pos w.O w.W w.U → ¬ pos w.u w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.W w.O w.U w.u w.H)) (pn (ap (cy2 x0)) (an (cy2 x1))) (gl (ag (ncy x2)) (al (ncy2 x3))) (gl (ag (ncy x4)) (al (ncy2 x5)))

lemma d382 (w : Witness) : pos w.O w.U w.W → pos w.E w.W w.H → ¬ pos w.O w.E w.W → ¬ pos w.U w.H w.W → ¬ pos w.O w.W w.H → ¬ pos w.U w.E w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.W w.O w.U w.E w.H) (pn (ap (cy2 x0)) (an (cyc x1))) (lg (al (ncy2 x2)) (ag (ncy2 x3))) (gl (ag (ncy x4)) (al (ncy2 x5)))

lemma d383 (w : Witness) : pos w.O w.W w.U → pos w.E w.H w.W → ¬ pos w.O w.W w.E → ¬ pos w.U w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.W w.O w.U w.E w.H) (np (an (cyc x0)) (ap (cy2 x1))) (gl (ag (ncy x2)) (al (ncy x3))) (lg (al (ncy2 x4)) (ag (ncy x5)))

lemma d384 (w : Witness) : pos w.O w.W w.U → pos w.E w.W w.H → ¬ pos w.O w.W w.E → ¬ pos w.U w.H w.W → ¬ pos w.O w.W w.H → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (plucker w.W w.O w.U w.E w.H) (nn (an (cyc x0)) (an (cyc x1))) (gg (ag (ncy x2)) (ag (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy x5)))

lemma d385 (w : Witness) : pos w.O w.W w.U → pos w.E w.H w.W → ¬ pos w.O w.W w.E → ¬ pos w.U w.W w.H → ¬ pos w.O w.W w.H → ¬ pos w.U w.E w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.W w.O w.U w.E w.H) (np (an (cyc x0)) (ap (cy2 x1))) (gl (ag (ncy x2)) (al (ncy x3))) (gl (ag (ncy x4)) (al (ncy2 x5)))

lemma d386 (w : Witness) : pos w.O w.E w.W → pos w.U w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.U w.E w.W → ¬ pos w.O w.U w.W → ¬ pos w.E w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.W w.O w.U w.E w.H)) (pp (ap (cy2 x0)) (ap (cyc x1))) (ll (al (ncy2 x2)) (al (ncy2 x3))) (ll (al (ncy2 x4)) (al (ncy2 x5)))

lemma d387 (w : Witness) : pos w.O w.W w.E → pos w.U w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.U w.W w.E → ¬ pos w.O w.W w.U → ¬ pos w.E w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.W w.O w.U w.E w.H)) (np (an (cyc x0)) (ap (cyc x1))) (lg (al (ncy2 x2)) (ag (ncy x3))) (gl (ag (ncy x4)) (al (ncy2 x5)))

lemma d388 (w : Witness) : pos w.T w.e w.W → pos w.U w.u w.W → ¬ pos w.T w.W w.U → ¬ pos w.u w.W w.e → ¬ pos w.T w.u w.W → ¬ pos w.U w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.W w.T w.U w.u w.e))) (pp (ap (cy2 x0)) (ap (cy2 x1))) (gg (ag (ncy x2)) (ag (ncy x3))) (ll (al (ncy2 x4)) (al (ncy x5)))

lemma d389 (w : Witness) : pos w.T w.W w.e → pos w.U w.W w.u → ¬ pos w.T w.U w.W → ¬ pos w.u w.e w.W → ¬ pos w.T w.W w.u → ¬ pos w.U w.e w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.W w.T w.U w.u w.e))) (nn (an (cyc x0)) (an (cyc x1))) (ll (al (ncy2 x2)) (al (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy2 x5)))

lemma d390 (w : Witness) : pos w.T w.W w.u → pos w.U w.H w.W → ¬ pos w.T w.H w.W → ¬ pos w.U w.u w.W → ¬ pos w.T w.W w.U → ¬ pos w.u w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (plucker w.W w.T w.U w.u w.H)) (nn (an (cyc x0)) (an (cy2 x1))) (ll (al (ncy2 x2)) (al (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy x5)))

lemma d391 (w : Witness) : pos w.T w.W w.U → pos w.E w.H w.W → ¬ pos w.T w.W w.E → ¬ pos w.U w.W w.H → ¬ pos w.T w.H w.W → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.W w.T w.U w.E w.H) (np (an (cyc x0)) (ap (cy2 x1))) (gl (ag (ncy x2)) (al (ncy x3))) (lg (al (ncy2 x4)) (ag (ncy x5)))

lemma d392 (w : Witness) : pos w.T w.H w.W → pos w.u w.e w.W → ¬ pos w.T w.u w.W → ¬ pos w.e w.H w.W → ¬ pos w.T w.W w.e → ¬ pos w.u w.H w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.W w.T w.u w.e w.H))) (pp (ap (cy2 x0)) (ap (cy2 x1))) (ll (al (ncy2 x2)) (al (ncy2 x3))) (gg (ag (ncy x4)) (ag (ncy2 x5)))

lemma d393 (w : Witness) : pos w.T w.W w.H → pos w.u w.W w.e → ¬ pos w.T w.W w.u → ¬ pos w.e w.W w.H → ¬ pos w.T w.e w.W → ¬ pos w.u w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => p3 (c3 (c3 (plucker w.W w.T w.u w.e w.H))) (nn (an (cyc x0)) (an (cyc x1))) (gg (ag (ncy x2)) (ag (ncy x3))) (ll (al (ncy2 x4)) (al (ncy x5)))

lemma d394 (w : Witness) : pos w.T w.u w.W → pos w.e w.W w.h → ¬ pos w.T w.e w.W → ¬ pos w.u w.h w.W → ¬ pos w.T w.W w.h → ¬ pos w.u w.e w.W → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.W w.T w.u w.e w.h) (pn (ap (cy2 x0)) (an (cyc x1))) (lg (al (ncy2 x2)) (ag (ncy2 x3))) (gl (ag (ncy x4)) (al (ncy2 x5)))

lemma d395 (w : Witness) : pos w.T w.H w.W → pos w.e w.h w.W → ¬ pos w.T w.W w.h → ¬ pos w.e w.H w.W → ¬ pos w.T w.e w.W → ¬ pos w.W w.h w.H → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.W w.T w.e w.H w.h)) (pn (ap (cy2 x0)) (an (cy2 x1))) (gl (ag (ncy x2)) (al (ncy2 x3))) (lg (al (ncy2 x4)) (ag x5))

lemma d396 (w : Witness) : pos w.T w.H w.W → pos w.e w.h w.W → ¬ pos w.T w.W w.h → ¬ pos w.e w.H w.W → ¬ pos w.T w.W w.e → ¬ pos w.W w.H w.h → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (c3 (plucker w.W w.T w.e w.H w.h)) (pn (ap (cy2 x0)) (an (cy2 x1))) (gl (ag (ncy x2)) (al (ncy2 x3))) (gl (ag (ncy x4)) (al x5))

lemma d397 (w : Witness) : pos w.U w.u w.h → pos w.e w.h w.W → ¬ pos w.U w.h w.e → ¬ pos w.u w.h w.W → ¬ pos w.U w.W w.h → ¬ pos w.u w.h w.e → False :=
  fun x0 x1 x2 x3 x4 x5 => n3 (plucker w.h w.U w.u w.e w.W) (pn (ap (cy2 x0)) (an (cyc x1))) (gl (ag (ncy x2)) (al (ncy x3))) (lg (al (ncy2 x4)) (ag (ncy x5)))

lemma d398 (w : Witness) : pos w.O w.T w.U → pos w.T w.u w.E → ¬ pos w.O w.T w.u → ¬ pos w.O w.T w.E → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.E w.U := (fun bad => d33 w bad)
  d285 w x0 x1 x2 x5 x3 x4

lemma d399 (w : Witness) : pos w.O w.T w.u → pos w.T w.U w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.u w.U → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.e w.u := (fun bad => d49 w bad)
  d286 w x0 x1 x2 x3 x4 x5

lemma d400 (w : Witness) : pos w.O w.T w.e → pos w.T w.U w.u → ¬ pos w.O w.U w.T → ¬ pos w.O w.T w.u → ¬ pos w.T w.e w.U → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.e w.u := (fun bad => d49 w bad)
  d287 w x0 x1 x2 x5 x3 x4

lemma d401 (w : Witness) : pos w.O w.U w.T → pos w.T w.E w.H → ¬ pos w.O w.E w.T → ¬ pos w.T w.H w.U → ¬ pos w.O w.T w.H → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.E w.U := (fun bad => d33 w bad)
  d302 w x0 x1 x2 x3 x4 x5

lemma d402 (w : Witness) : pos w.O w.T w.u → pos w.T w.W w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.u w.W → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.u w.e := (fun bad => d50 w bad)
  d318 w x0 x1 x2 x3 x4 x5

lemma d403 (w : Witness) : pos w.O w.T w.u → pos w.T w.e w.W → ¬ pos w.O w.T w.e → ¬ pos w.T w.W w.u → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.e w.u := (fun bad => d49 w bad)
  d319 w x0 x1 x2 x3 x4 x5

lemma d404 (w : Witness) : pos w.O w.T w.u → pos w.T w.W w.e → ¬ pos w.O w.T w.e → ¬ pos w.T w.u w.W → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.e w.u := (fun bad => d49 w bad)
  d320 w x0 x1 x2 x3 x4 x5

lemma d405 (w : Witness) : pos w.O w.e w.T → pos w.T w.u w.W → ¬ pos w.O w.W w.T → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.e w.u := (fun bad => d49 w bad)
  d321 w x0 x1 x2 x5 x3 x4

lemma d406 (w : Witness) : pos w.O w.e w.T → pos w.T w.u w.W → ¬ pos w.O w.T w.W → ¬ pos w.O w.u w.T → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.u w.e := (fun bad => d50 w bad)
  d322 w x0 x1 x2 x5 x3 x4

lemma d407 (w : Witness) : pos w.T w.h w.U → pos w.T w.E w.W → ¬ pos w.T w.h w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.E w.h → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.U w.E := (fun bad => d34 w bad)
  d351 w x0 x1 x5 x2 x3 x4

lemma d408 (w : Witness) : pos w.T w.h w.U → pos w.T w.E w.W → ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.E w.h → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.E w.U := (fun bad => d33 w bad)
  d352 w x0 x1 x5 x2 x3 x4

lemma d409 (w : Witness) : pos w.T w.H w.u → pos w.T w.e w.W → ¬ pos w.T w.W w.H → ¬ pos w.T w.u w.W → ¬ pos w.T w.e w.H → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.e w.u := (fun bad => d49 w bad)
  d356 w x0 x1 x5 x2 x3 x4

lemma d410 (w : Witness) : pos w.T w.u w.W → pos w.T w.h w.e → ¬ pos w.T w.u w.h → ¬ pos w.T w.e w.W → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.e w.u := (fun bad => d49 w bad)
  d357 w x0 x1 x2 x3 x5 x4

lemma d411 (w : Witness) : block w.T w.W w.h w.u w.e → False :=
  fun x0 =>
  let x1 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d160 w x0 bad)
  let x2 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d161 w x0 bad)
  let x3 : ¬ pos w.T w.u w.W := (fun bad => d17 w bad x1)
  let x4 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x2 bad)
  d65 w x3 x4

lemma d412 (w : Witness) : block w.U w.W w.h w.O w.u → meet w.O w.U w.W w.h → False :=
  fun x0 x1 =>
  let x2 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d138 w x0 bad)
  let x3 : pos w.O w.U w.h := Classical.byContradiction (fun bad => d140 w x0 bad)
  d187 w x1 x2 x3

lemma d413 (w : Witness) : pos w.T w.u w.U → ¬ pos w.U w.u w.e → pos w.U w.h w.e → ¬ pos w.U w.u w.h → ¬ pos w.T w.U w.h → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d360 w x0 x2 bad x3 x4 x1)
  d60 w x5 x1

lemma d414 (w : Witness) : ¬ pos w.O w.u w.T → pos w.O w.W w.T → ¬ pos w.T w.U w.h → ¬ pos w.T w.W w.U → pos w.T w.u w.W → block w.U w.W w.h w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x1)
  let x7 : ¬ pos w.T w.W w.u := (fun bad => d17 w x4 bad)
  let x8 : pos w.U w.h w.u := Classical.byContradiction (fun bad => d168 w x5 bad)
  let x9 : ¬ pos w.U w.u w.h := (fun bad => d22 w bad x8)
  let x10 : pos w.U w.h w.e := Classical.byContradiction (fun bad => d169 w x5 bad)
  let x11 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x0)
  let x12 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x11 bad)
  let x13 : ¬ pos w.T w.U w.u := (fun bad => d296 w x1 bad x11 x7 x0 x3)
  let x14 : pos w.T w.u w.U := Classical.byContradiction (fun bad => d289 w x12 x4 x0 x3 x6 bad)
  let x15 : ¬ pos w.U w.u w.e := (fun bad => d58 w x13 bad)
  d413 w x14 x15 x10 x9 x2

lemma d415 (w : Witness) : pos w.T w.W w.h → pos w.T w.U w.W → meet w.U w.T w.W w.h → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.T w.U w.h := (fun bad => d191 w x2 x1 bad)
  let x4 : ¬ pos w.T w.W w.U := (fun bad => d15 w x1 bad)
  let x5 : ¬ pos w.U w.W w.h := (fun bad => d192 w x2 bad x0)
  d248 w x0 x5 x3 x4

lemma d416 (w : Witness) : pos w.T w.u w.U → ¬ pos w.T w.U w.h → block w.U w.W w.h w.u w.e → False :=
  fun x0 x1 x2 =>
  let x3 : pos w.U w.h w.u := Classical.byContradiction (fun bad => d168 w x2 bad)
  let x4 : ¬ pos w.U w.u w.h := (fun bad => d22 w bad x3)
  let x5 : pos w.U w.h w.e := Classical.byContradiction (fun bad => d169 w x2 bad)
  let x6 : ¬ pos w.T w.U w.u := (fun bad => d13 w bad x0)
  let x7 : pos w.U w.u w.e := Classical.byContradiction (fun bad => d413 w x0 bad x5 x4 x1)
  d58 w x6 x7

lemma d417 (w : Witness) : pos w.T w.U w.W → block w.U w.W w.h w.u w.e → meet w.U w.T w.W w.h → False :=
  fun x0 x1 x2 =>
  let x3 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x1 bad)
  let x4 : ¬ pos w.U w.u w.W := (fun bad => d21 w bad x3)
  let x5 : pos w.U w.h w.u := Classical.byContradiction (fun bad => d168 w x1 bad)
  let x6 : ¬ pos w.T w.U w.h := (fun bad => d191 w x2 x0 bad)
  let x7 : ¬ pos w.T w.u w.U := (fun bad => d416 w bad x6 x1)
  let x8 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d361 w x0 x5 x6 x4 x7 bad)
  let x9 : ¬ pos w.U w.W w.h := (fun bad => d26 w bad x8)
  let x10 : ¬ pos w.T w.h w.W := (fun bad => d193 w x2 x8 bad)
  d249 w x0 x9 x10 x6

lemma d418 (w : Witness) : ¬ pos w.T w.u w.U → ¬ pos w.T w.U w.W → pos w.U w.W w.e → pos w.U w.W w.u → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ pos w.U w.e w.W := (fun bad => d23 w bad x2)
  let x5 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d238 w x3 bad x1 x0)
  let x6 : ¬ pos w.T w.u w.W := (fun bad => d17 w bad x5)
  let x7 : ¬ pos w.u w.W w.e := (fun bad => d65 w x6 bad)
  let x8 : ¬ pos w.T w.W w.e := (fun bad => d68 w bad x7)
  let x9 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d243 w x2 x8 x1 bad)
  let x10 : ¬ pos w.T w.U w.e := (fun bad => d14 w bad x9)
  let x11 : pos w.U w.e w.u := Classical.byContradiction (fun bad => d359 w x9 x3 x1 bad x0 x4)
  d61 w x10 x11

lemma d419 (w : Witness) : block w.U w.W w.h w.u w.e → meet w.U w.T w.W w.h → False :=
  fun x0 x1 =>
  let x2 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x0 bad)
  let x3 : pos w.U w.W w.e := Classical.byContradiction (fun bad => d167 w x0 bad)
  let x4 : ¬ pos w.U w.e w.W := (fun bad => d23 w bad x3)
  let x5 : ¬ pos w.T w.U w.W := (fun bad => d417 w bad x0 x1)
  let x6 : pos w.T w.u w.U := Classical.byContradiction (fun bad => d418 w bad x5 x3 x2)
  let x7 : ¬ pos w.T w.U w.u := (fun bad => d13 w bad x6)
  let x8 : ¬ pos w.U w.u w.e := (fun bad => d58 w x7 bad)
  let x9 : ¬ pos w.T w.e w.U := (fun bad => d60 w bad x8)
  let x10 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d243 w x3 bad x5 x9)
  let x11 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x10)
  let x12 : ¬ pos w.u w.e w.W := (fun bad => d67 w x11 bad)
  let x13 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x12)
  d389 w x10 x2 x5 x12 x13 x4

lemma d420 (w : Witness) : wall w.H w.W w.U w.E → ¬ pos w.O w.W w.E → pos w.O w.W w.U → ¬ pos w.U w.E w.W → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.U w.H w.W := Classical.byContradiction (fun bad => d109 w x0 bad)
  let x6 : pos w.E w.H w.W := Classical.byContradiction (fun bad => d110 w x0 bad)
  let x7 : ¬ pos w.U w.W w.H := (fun bad => d25 w bad x5)
  let x8 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d383 w x2 x6 x1 x7 bad x4)
  let x9 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d385 w x2 x6 x1 x7 bad x3)
  d11 w x9 x8

lemma d421 (w : Witness) : wall w.W w.H w.U w.E → ¬ pos w.O w.W w.U → pos w.O w.U w.W → pos w.O w.W w.E → ¬ pos w.U w.E w.W → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.E w.W := (fun bad => d8 w bad x3)
  let x7 : pos w.U w.W w.H := Classical.byContradiction (fun bad => d107 w x0 bad)
  let x8 : pos w.E w.W w.H := Classical.byContradiction (fun bad => d108 w x0 bad)
  let x9 : ¬ pos w.U w.H w.W := (fun bad => d25 w x7 bad)
  let x10 : ¬ pos w.E w.H w.W := (fun bad => d30 w x8 bad)
  let x11 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d382 w x2 x8 x6 x9 bad x4)
  let x12 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d387 w x3 x7 bad x5 x1 x10)
  d11 w x11 x12

lemma d422 (w : Witness) : pos w.O w.H w.W → pos w.O w.W w.u → meet w.O w.u w.W w.H → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.O w.H w.u := (fun bad => d172 w x2 x1 bad)
  let x4 : ¬ pos w.O w.W w.H := (fun bad => d11 w bad x0)
  let x5 : ¬ pos w.u w.H w.W := (fun bad => d174 w x2 x0 bad)
  d235 w x1 x5 x4 x3

lemma d423 (w : Witness) : ¬ pos w.T w.H w.W → wall w.H w.W w.U w.E → ¬ pos w.T w.W w.U → ¬ pos w.T w.W w.E → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.E w.H w.W := Classical.byContradiction (fun bad => d110 w x1 bad)
  let x5 : pos w.U w.H w.W := Classical.byContradiction (fun bad => d109 w x1 bad)
  let x6 : pos w.T w.U w.H := Classical.byContradiction (fun bad => d246 w x5 x0 bad x2)
  let x7 : pos w.T w.E w.H := Classical.byContradiction (fun bad => d258 w x4 x0 bad x3)
  let x8 : ¬ pos w.T w.H w.U := (fun bad => d16 w x6 bad)
  let x9 : pos w.U w.E w.H := Classical.byContradiction (fun bad => d46 w x7 bad)
  d44 w x8 x9

lemma d424 (w : Witness) : pos w.T w.H w.W → pos w.e w.h w.W → ¬ pos w.T w.W w.h → ¬ pos w.T w.W w.e → ¬ pos w.T w.e w.W → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x6 : ¬ pos w.e w.H w.W := (fun bad => d183 w x5 x0 bad)
  let x7 : pos w.W w.h w.H := Classical.byContradiction (fun bad => d395 w x0 x1 x2 x6 x4 bad)
  let x8 : pos w.W w.H w.h := Classical.byContradiction (fun bad => d396 w x0 x1 x2 x6 x3 bad)
  d31 w x8 x7

lemma d425 (w : Witness) : ¬ pos w.O w.T w.U → pos w.O w.T w.h → pos w.O w.T w.W → ¬ pos w.T w.W w.U → ¬ pos w.T w.W w.h → meet w.O w.U w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.h w.T := (fun bad => d3 w x1 bad)
  let x7 : ¬ pos w.O w.W w.T := (fun bad => d1 w x2 bad)
  let x8 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x0 bad)
  let x9 : ¬ pos w.T w.h w.U := (fun bad => d312 w x2 bad x6 x3 x0 x4)
  let x10 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x8 x3 bad x7)
  let x11 : pos w.O w.U w.h := Classical.byContradiction (fun bad => d211 w x1 x9 bad x0)
  d187 w x5 x10 x11

lemma d426 (w : Witness) : wall w.W w.H w.U w.E → ¬ pos w.O w.W w.H → ¬ pos w.O w.W w.E → ¬ pos w.O w.u w.H → ¬ pos w.O w.U w.u → pos w.O w.u w.W → ¬ block w.T w.W w.H w.O w.U → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x1)
  let x9 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x7)
  let x10 : ¬ pos w.U w.W w.E := (fun bad => d39 w x7 bad)
  let x11 : pos w.U w.W w.H := Classical.byContradiction (fun bad => d107 w x0 bad)
  let x12 : pos w.E w.W w.H := Classical.byContradiction (fun bad => d108 w x0 bad)
  let x13 : ¬ pos w.U w.H w.W := (fun bad => d25 w x11 bad)
  let x14 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x13)
  let x15 : ¬ pos w.O w.W w.U := (fun bad => d384 w bad x12 x2 x13 x1 x10)
  let x16 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x15)
  let x17 : ¬ pos w.O w.U w.H := (fun bad => d282 w bad x5 x4 x1 x15 x3)
  let x18 : wall w.O w.U w.W w.H := Classical.byContradiction (fun bad => d102 w bad x16 x8 x14 x9 x6)
  d91 w x18 x17

lemma d427 (w : Witness) : ¬ pos w.O w.W w.U → ¬ pos w.O w.W w.H → ¬ pos w.O w.u w.H → ¬ pos w.O w.U w.u → pos w.O w.u w.W → pos w.O w.T w.W → ¬ pos w.T w.W w.U → ¬ pos w.T w.H w.W → ¬ block w.T w.O w.U w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x1)
  let x10 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x6)
  let x11 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x0)
  let x12 : ¬ pos w.U w.H w.W := (fun bad => d364 w x5 bad x0 x7 x1 x6)
  let x13 : ¬ pos w.O w.U w.H := (fun bad => d282 w bad x4 x3 x1 x0 x2)
  let x14 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x12)
  let x15 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x13)
  d102 w x15 x11 x9 x14 x8 x10

lemma d428 (w : Witness) : ¬ pos w.O w.u w.T → pos w.O w.W w.T → ¬ pos w.T w.u w.W → pos w.T w.u w.U → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x0)
  d297 w x1 x3 x5 x2 x0 x4

lemma d429 (w : Witness) : pos w.O w.W w.U → ¬ wall w.W w.H w.U w.E → ¬ pos w.O w.W w.E → ¬ pos w.U w.W w.E → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d115 w bad x2)
  let x6 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x3)
  let x7 : ¬ pos w.U w.E w.W := (fun bad => d37 w x4 bad)
  let x8 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x7)
  let x9 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d119 w bad x8)
  let x10 : ¬ wall w.U w.E w.W w.H := (fun bad => d103 w bad x7)
  let x11 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d120 w bad x4)
  let x12 : ¬ pos w.O w.U w.W := (fun bad => d4 w bad x0)
  let x13 : ¬ wall w.H w.W w.U w.E := (fun bad => d420 w bad x2 x0 x7 x3)
  let x14 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x12)
  d122 w x10 x6 x1 x13 x14 x5 x9 x11

lemma d430 (w : Witness) : ¬ pos w.O w.W w.H → meet w.O w.u w.W w.H → pos w.O w.u w.W → ¬ pos w.U w.u w.W → ¬ pos w.O w.U w.u → ¬ pos w.O w.W w.E → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ pos w.O w.u w.H := (fun bad => d171 w x1 x2 bad)
  let x9 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x6)
  let x10 : ¬ pos w.U w.W w.E := (fun bad => d39 w x6 bad)
  let x11 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x7)
  let x12 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x0)
  let x13 : ¬ wall w.W w.H w.U w.E := (fun bad => d426 w bad x0 x5 x8 x4 x2 x11 x6)
  let x14 : ¬ pos w.O w.W w.U := (fun bad => d429 w bad x13 x5 x10 x7)
  let x15 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x14)
  let x16 : ¬ pos w.O w.U w.H := (fun bad => d282 w bad x2 x4 x0 x14 x8)
  let x17 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x16)
  let x18 : wall w.H w.W w.O w.U := Classical.byContradiction (fun bad => d102 w x17 x15 x12 bad x9 x11)
  let x19 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d96 w x18 bad)
  let x20 : pos w.U w.H w.W := Classical.byContradiction (fun bad => d97 w x18 bad)
  let x21 : ¬ pos w.u w.H w.W := (fun bad => d174 w x1 x19 bad)
  d381 w x2 x20 x0 x3 x14 x21

lemma d431 (w : Witness) : meet w.O w.u w.W w.H → pos w.O w.u w.W → ¬ pos w.U w.u w.W → ¬ pos w.O w.U w.u → ¬ pos w.O w.W w.E → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.U → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : ¬ pos w.O w.u w.H := (fun bad => d171 w x0 x1 bad)
  let x8 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d430 w bad x0 x1 x2 x3 x4 x5 x6)
  let x9 : ¬ pos w.O w.H w.W := (fun bad => d11 w x8 bad)
  let x10 : ¬ pos w.u w.W w.H := (fun bad => d173 w x0 x8 bad)
  d236 w x1 x10 x9 x7

lemma d432 (w : Witness) : pos w.T w.H w.e → pos w.O w.T w.W → ¬ pos w.O w.T w.e → ¬ pos w.O w.H w.T → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x6 : ¬ pos w.T w.W w.e := (fun bad => d181 w x5 bad x0)
  d337 w x1 x0 x3 x6 x2 x4

lemma d433 (w : Witness) : pos w.T w.W w.e → ¬ pos w.T w.H w.e → pos w.O w.T w.H → ¬ pos w.O w.T w.e → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x6 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d341 w x2 x0 x3 bad x4 x1)
  let x7 : ¬ pos w.e w.H w.W := (fun bad => d183 w x5 x6 bad)
  let x8 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d263 w x6 x7 x1 bad)
  d18 w x8 x0

lemma d434 (w : Witness) : pos w.T w.H w.W → pos w.T w.W w.e → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x3 : ¬ pos w.T w.H w.e := (fun bad => d181 w x2 x1 bad)
  let x4 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x1)
  let x5 : ¬ pos w.e w.H w.W := (fun bad => d183 w x2 x0 bad)
  d263 w x0 x5 x3 x4

lemma d435 (w : Witness) : ¬ pos w.T w.U w.W → ¬ pos w.T w.e w.U → ¬ wall w.U w.E w.W w.H → ¬ pos w.T w.W w.U → ¬ block w.T w.U w.E w.W w.H → ¬ block w.O w.U w.E w.W w.H → pos w.T w.W w.e → ¬ pos w.O w.H w.T → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let x10 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x11 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d120 w bad x3)
  let x12 : ¬ pos w.T w.H w.W := (fun bad => d434 w bad x6)
  let x13 : ¬ pos w.T w.H w.e := (fun bad => d181 w x10 x6 bad)
  let x14 : ¬ pos w.U w.W w.E := (fun bad => d39 w x0 bad)
  let x15 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x14)
  let x16 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x14)
  let x17 : ¬ pos w.T w.H w.U := (fun bad => d355 w bad x6 x1 x12 x0 x13)
  let x18 : ¬ wall w.H w.W w.U w.E := (fun bad => d423 w x12 bad x3 x15)
  let x19 : ¬ pos w.O w.H w.U := (fun bad => d209 w bad x17 x7 x9)
  let x20 : ¬ pos w.U w.W w.H := (fun bad => d245 w bad x8 x17 x0)
  let x21 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d116 w bad x19)
  let x22 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x20)
  d122 w x2 x16 x22 x18 x5 x21 x4 x11

lemma d436 (w : Witness) : ¬ pos w.T w.h w.W → meet w.O w.U w.W w.h → ¬ pos w.O w.W w.U → pos w.T w.U w.W → ¬ pos w.T w.W w.U → pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x3 bad)
  let x8 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x7)
  let x9 : ¬ pos w.T w.h w.E := (fun bad => d198 w x6 x8 bad)
  let x10 : ¬ pos w.U w.h w.E := (fun bad => d48 w x9 bad)
  let x11 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x10)
  let x12 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x3 bad x0 x11)
  let x13 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d366 w x5 x12 x2 x0 bad x4)
  d189 w x1 x13 x12

lemma d437 (w : Witness) : pos w.T w.h w.W → ¬ pos w.T w.h w.E → ¬ pos w.T w.E w.W → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : ¬ pos w.E w.h w.W := (fun bad => d200 w x3 x0 bad)
  d259 w x0 x4 x1 x2

lemma d438 (w : Witness) : ¬ pos w.T w.u w.h → ¬ block w.U w.u w.e w.W w.h → ¬ block w.O w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ pos w.T w.h w.W → ¬ block w.U w.W w.h w.u w.e → pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x9 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x7)
  let x10 : ¬ pos w.u w.e w.W := (fun bad => d67 w x9 bad)
  let x11 : ¬ wall w.u w.e w.W w.h := (fun bad => d142 w bad x10)
  let x12 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x10)
  let x13 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x7 bad)
  let x14 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d65 w bad x13)
  let x15 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d159 w bad x9)
  let x16 : ¬ pos w.u w.h w.e := (fun bad => d78 w x0 bad)
  let x17 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x5 x0 x12)
  let x18 : ¬ wall w.e w.u w.W w.h := (fun bad => d145 w bad x16)
  let x19 : ¬ wall w.h w.W w.u w.e := (fun bad => d148 w bad x17)
  let x20 : ¬ pos w.e w.W w.h := (fun bad => d394 w x14 bad x9 x17 x3 x10)
  let x21 : wall w.W w.h w.u w.e := Classical.byContradiction (fun bad => d170 w x11 x18 bad x19 x4 x2 x15 x8 x1 x6)
  d147 w x21 x20

lemma d439 (w : Witness) : pos w.O w.h w.T → ¬ pos w.T w.E w.h → pos w.O w.W w.E → pos w.O w.W w.T → pos w.O w.T w.E → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x6 : ¬ pos w.O w.T w.h := (fun bad => d3 w bad x0)
  let x7 : ¬ pos w.O w.h w.E := (fun bad => d201 w x5 x3 x2 x0 bad)
  d223 w x4 x1 x7 x6

lemma d440 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.U w.h w.W → pos w.T w.U w.W → ¬ pos w.T w.U w.u → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x2 bad)
  let x6 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x5)
  let x7 : ¬ pos w.T w.h w.E := (fun bad => d198 w x4 x6 bad)
  let x8 : ¬ pos w.U w.h w.E := (fun bad => d48 w x7 bad)
  let x9 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x8)
  let x10 : pos w.U w.u w.W := Classical.byContradiction (fun bad => d162 w x0 bad)
  let x11 : pos w.U w.u w.h := Classical.byContradiction (fun bad => d163 w x0 bad)
  let x12 : ¬ pos w.U w.W w.u := (fun bad => d21 w x10 bad)
  d362 w x2 x11 x9 x12 x3 x1

lemma d441 (w : Witness) : pos w.O w.h w.T → ¬ pos w.T w.h w.W → ¬ pos w.T w.E w.W → pos w.O w.W w.E → pos w.O w.W w.T → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x7 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x6)
  let x8 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x7)
  let x9 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x8 bad)
  let x10 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x9 bad)
  let x11 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x10 bad)
  let x12 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x11)
  let x13 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x12)
  let x14 : ¬ pos w.O w.E w.T := (fun bad => d86 w bad x5)
  let x15 : ¬ pos w.O w.T w.h := (fun bad => d3 w bad x0)
  let x16 : pos w.T w.E w.h := Classical.byContradiction (fun bad => d439 w x0 bad x3 x4 x13)
  d333 w x4 x16 x15 x2 x14 x1

lemma d442 (w : Witness) : block w.O w.W w.h w.u w.e → ¬ pos w.O w.h w.T → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x2)
  let x4 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x3)
  let x5 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x4 bad)
  let x6 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x5 bad)
  let x7 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x6 bad)
  let x8 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x7)
  let x9 : pos w.O w.h w.u := Classical.byContradiction (fun bad => d156 w x0 bad)
  let x10 : pos w.O w.h w.e := Classical.byContradiction (fun bad => d157 w x0 bad)
  let x11 : pos w.O w.e w.h := Classical.byContradiction (fun bad => d278 w x8 x9 x1 x2 x3 bad)
  d10 w x11 x10

lemma d443 (w : Witness) : ¬ pos w.T w.E w.W → pos w.O w.W w.E → pos w.O w.W w.T → pos w.T w.W w.e → ¬ pos w.O w.H w.T → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x8 : ¬ pos w.O w.E w.W := (fun bad => d8 w bad x1)
  let x9 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d112 w bad x8)
  let x10 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x2)
  let x11 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x3)
  let x12 : ¬ pos w.u w.e w.W := (fun bad => d67 w x11 bad)
  let x13 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x12)
  let x14 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x3 bad)
  let x15 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d65 w bad x14)
  let x16 : ¬ pos w.O w.u w.e := (fun bad => d55 w x6 bad)
  let x17 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x16)
  let x18 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x17)
  let x19 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x18 bad)
  let x20 : ¬ pos w.U w.E w.W := (fun bad => d41 w x0 bad)
  let x21 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d119 w bad x0)
  let x22 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x20)
  let x23 : ¬ wall w.U w.E w.W w.H := (fun bad => d103 w bad x20)
  let x24 : ¬ pos w.T w.U w.u := (fun bad => d296 w x2 bad x18 x13 x17 x22)
  let x25 : pos w.T w.u w.U := Classical.byContradiction (fun bad => d289 w x19 x15 x17 x22 x10 bad)
  let x26 : ¬ pos w.U w.u w.e := (fun bad => d58 w x24 bad)
  let x27 : ¬ pos w.T w.e w.U := (fun bad => d60 w bad x26)
  let x28 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d435 w bad x27 x23 x22 x21 x9 x3 x4 x5 x18)
  let x29 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x28 bad)
  let x30 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x29)
  let x31 : ¬ pos w.T w.h w.E := (fun bad => d198 w x7 x30 bad)
  let x32 : ¬ pos w.U w.h w.E := (fun bad => d48 w x31 bad)
  let x33 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x32)
  let x34 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d416 w x25 x33 bad)
  let x35 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x31 x0)
  let x36 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x28 bad x35 x33)
  let x37 : ¬ pos w.U w.h w.W := (fun bad => d26 w x36 bad)
  let x38 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d440 w bad x37 x28 x24)
  let x39 : ¬ pos w.O w.h w.T := (fun bad => d441 w bad x35 x0 x1 x2 x6)
  let x40 : ¬ pos w.T w.u w.h := (fun bad => d326 w x2 bad x39 x13 x17 x35)
  let x41 : ¬ pos w.u w.h w.e := (fun bad => d78 w x40 bad)
  let x42 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x35 x40 x13)
  let x43 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x39 x16)
  let x44 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d233 w x2 x35 bad x39)
  let x45 : ¬ meet w.O w.U w.W w.h := (fun bad => d189 w bad x44 x36)
  let x46 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d196 w x45 bad)
  let x47 : ¬ pos w.T w.W w.h := (fun bad => d415 w bad x28 x46)
  let x48 : block w.O w.u w.e w.W w.h := Classical.byContradiction (fun bad => d438 w x40 x38 x43 x47 bad x35 x34 x3)
  let x49 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d150 w x48 bad)
  let x50 : pos w.O w.u w.h := Classical.byContradiction (fun bad => d151 w x48 bad)
  let x51 : ¬ pos w.O w.W w.u := (fun bad => d7 w x49 bad)
  d363 w x50 x14 x16 x42 x51 x41

lemma d444 (w : Witness) : block w.O w.u w.e w.W w.h → ¬ pos w.u w.h w.W → ¬ pos w.u w.h w.e → pos w.u w.W w.e → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d150 w x0 bad)
  let x6 : pos w.O w.u w.h := Classical.byContradiction (fun bad => d151 w x0 bad)
  let x7 : ¬ pos w.O w.W w.u := (fun bad => d7 w x5 bad)
  d363 w x6 x3 x4 x1 x7 x2

lemma d445 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.U w.W w.h → pos w.e w.h w.W → ¬ pos w.u w.h w.W → ¬ pos w.u w.h w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.U w.u w.h := Classical.byContradiction (fun bad => d163 w x0 bad)
  let x6 : pos w.U w.e w.h := Classical.byContradiction (fun bad => d165 w x0 bad)
  let x7 : pos w.U w.h w.e := Classical.byContradiction (fun bad => d397 w x5 x2 bad x3 x1 x4)
  d24 w x6 x7

lemma d446 (w : Witness) : block w.U w.W w.h w.u w.e → ¬ pos w.T w.U w.W → pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x2)
  let x4 : ¬ pos w.u w.e w.W := (fun bad => d67 w x3 bad)
  let x5 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x4)
  let x6 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x0 bad)
  let x7 : pos w.U w.W w.e := Classical.byContradiction (fun bad => d167 w x0 bad)
  let x8 : pos w.U w.e w.W := Classical.byContradiction (fun bad => d389 w x2 x6 x1 x4 x5 bad)
  d23 w x8 x7

lemma d447 (w : Witness) : pos w.T w.W w.h → pos w.T w.E w.W → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x3 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d40 w x1 bad)
  let x4 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d37 w bad x3)
  let x5 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x4)
  let x6 : ¬ pos w.U w.W w.E := (fun bad => d39 w x5 bad)
  let x7 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x6)
  let x8 : ¬ pos w.T w.E w.h := (fun bad => d197 w x2 x1 bad)
  let x9 : ¬ pos w.E w.W w.h := (fun bad => d199 w x2 x0 bad)
  d261 w x0 x9 x8 x7

lemma d448 (w : Witness) : ¬ pos w.T w.h w.W → ¬ pos w.O w.h w.T → pos w.T w.E w.W → pos w.O w.W w.T → pos w.T w.W w.e → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : ¬ pos w.T w.W w.h := (fun bad => d447 w bad x2)
  let x8 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d40 w x2 bad)
  let x9 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d37 w bad x8)
  let x10 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x9)
  let x11 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d446 w bad x10 x4)
  let x12 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x1 x5)
  let x13 : ¬ pos w.T w.E w.h := (fun bad => d197 w x6 x2 bad)
  let x14 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x4)
  let x15 : ¬ pos w.u w.e w.W := (fun bad => d67 w x14 bad)
  let x16 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x15)
  let x17 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x4 bad)
  let x18 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d65 w bad x17)
  let x19 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x5)
  let x20 : ¬ pos w.T w.h w.U := (fun bad => d407 w bad x2 x0 x10 x13)
  let x21 : ¬ pos w.T w.u w.h := (fun bad => d326 w x3 bad x1 x16 x19 x0)
  let x22 : ¬ pos w.u w.h w.e := (fun bad => d78 w x21 bad)
  let x23 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x0 x21 x16)
  let x24 : ¬ pos w.T w.h w.e := (fun bad => d410 w x18 bad x21 x14 x0)
  let x25 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d444 w bad x23 x22 x17 x5)
  let x26 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x9 bad x7 x20)
  let x27 : pos w.e w.h w.W := Classical.byContradiction (fun bad => d266 w x4 bad x7 x24)
  let x28 : block w.U w.u w.e w.W w.h := Classical.byContradiction (fun bad => d438 w x21 bad x12 x7 x25 x0 x11 x4)
  let x29 : ¬ pos w.U w.W w.h := (fun bad => d26 w bad x26)
  d445 w x28 x29 x27 x23 x22

lemma d449 (w : Witness) : pos w.O w.W w.E → ¬ pos w.O w.H w.W → pos w.O w.W w.T → pos w.T w.W w.e → ¬ pos w.O w.H w.T → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x9 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x1)
  let x10 : ¬ pos w.T w.H w.W := (fun bad => d434 w bad x3)
  let x11 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x2)
  let x12 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x11)
  let x13 : ¬ pos w.T w.H w.e := (fun bad => d181 w x7 x3 bad)
  let x14 : ¬ pos w.O w.u w.e := (fun bad => d55 w x6 bad)
  let x15 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x14)
  let x16 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x15)
  let x17 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x16 bad)
  let x18 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x17 bad)
  let x19 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x18 bad)
  let x20 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x19)
  let x21 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x20)
  let x22 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d443 w bad x0 x2 x3 x4 x5 x6)
  let x23 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d40 w x22 bad)
  let x24 : ¬ pos w.T w.E w.h := (fun bad => d197 w x8 x22 bad)
  let x25 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d37 w bad x23)
  let x26 : ¬ pos w.O w.h w.T := (fun bad => d439 w bad x24 x0 x2 x21)
  let x27 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x25)
  let x28 : ¬ pos w.U w.W w.E := (fun bad => d39 w x27 bad)
  let x29 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x27)
  let x30 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x28)
  let x31 : ¬ pos w.T w.W w.h := (fun bad => d447 w bad x22)
  let x32 : pos w.T w.h w.W := Classical.byContradiction (fun bad => d448 w bad x26 x22 x2 x3 x14)
  let x33 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x22 x31 x27 x24)
  let x34 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d332 w x21 x32 x11 x24 bad x30)
  let x35 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x25 bad x31 x33)
  let x36 : pos w.O w.U w.h := Classical.byContradiction (fun bad => d211 w x34 x33 bad x16)
  let x37 : ¬ meet w.U w.T w.W w.h := (fun bad => d193 w bad x35 x32)
  let x38 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x37)
  let x39 : ¬ pos w.O w.U w.W := (fun bad => d187 w x38 bad x36)
  let x40 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x39)
  let x41 : ¬ pos w.U w.W w.H := (fun bad => d365 w x2 bad x39 x5 x1 x27)
  let x42 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x41)
  let x43 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x40 bad x42 x9 x29 x12)
  let x44 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x43 bad)
  let x45 : pos w.T w.H w.U := Classical.byContradiction (fun bad => d209 w x44 bad x4 x16)
  let x46 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d354 w x45 x3 bad x5 x27 x13)
  let x47 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d355 w x45 x3 bad x10 x27 x13)
  d14 w x46 x47

lemma d450 (w : Witness) : ¬ pos w.O w.H w.W → pos w.O w.W w.T → pos w.T w.W w.e → ¬ pos w.O w.H w.T → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x7 : ¬ pos w.T w.H w.W := (fun bad => d434 w bad x2)
  let x8 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x1)
  let x9 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x8)
  let x10 : ¬ pos w.T w.H w.e := (fun bad => d181 w x6 x2 bad)
  let x11 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x12 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x11)
  let x13 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x12)
  let x14 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x13 bad)
  let x15 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x14 bad)
  let x16 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x15 bad)
  let x17 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x16)
  let x18 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x17)
  let x19 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x11)
  let x20 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x0)
  let x21 : ¬ pos w.O w.W w.E := (fun bad => d449 w bad x0 x1 x2 x3 x4 x5)
  let x22 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d221 w x18 bad x21 x8)
  let x23 : ¬ pos w.O w.U w.W := (fun bad => d268 w x18 bad x8 x19 x13 x21)
  let x24 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d40 w x22 bad)
  let x25 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x23)
  let x26 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d37 w bad x24)
  let x27 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x26)
  let x28 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x27)
  let x29 : ¬ pos w.U w.W w.H := (fun bad => d365 w x1 bad x23 x4 x0 x27)
  let x30 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x29)
  let x31 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x25 bad x30 x20 x28 x9)
  let x32 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x31 bad)
  let x33 : pos w.T w.H w.U := Classical.byContradiction (fun bad => d209 w x32 bad x3 x13)
  let x34 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d354 w x33 x2 bad x4 x27 x10)
  let x35 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d355 w x33 x2 bad x7 x27 x10)
  d14 w x34 x35

lemma d451 (w : Witness) : pos w.T w.W w.e → pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.O w.H w.T := (fun bad => d2 w x1 bad)
  let x6 : ¬ pos w.T w.H w.e := (fun bad => d181 w x4 x0 bad)
  let x7 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d433 w x0 x6 x1 x3 bad)
  let x8 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x7)
  let x9 : ¬ pos w.T w.H w.W := (fun bad => d434 w bad x0)
  let x10 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d450 w bad x7 x0 x5 x2 x3)
  d228 w x10 x9 x5 x8

lemma d452 (w : Witness) : ¬ pos w.T w.W w.u → meet w.u w.T w.W w.H → pos w.T w.H w.U → ¬ pos w.T w.u w.U → pos w.T w.W w.U → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.T w.U w.H := (fun bad => d16 w bad x2)
  let x7 : pos w.U w.u w.W := Classical.byContradiction (fun bad => d239 w x4 bad x0 x3)
  let x8 : ¬ pos w.T w.H w.u := (fun bad => d344 w x4 bad x6 x0 x3 x5)
  let x9 : ¬ pos w.U w.u w.H := (fun bad => d178 w x1 x7 bad x4 x2)
  d240 w x2 x9 x8 x3

lemma d453 (w : Witness) : ¬ pos w.O w.U w.W → ¬ pos w.O w.u w.U → ¬ pos w.T w.u w.U → pos w.T w.W w.U → ¬ pos w.T w.H w.W → pos w.O w.W w.T → ¬ pos w.T w.u w.W → ¬ pos w.O w.H w.T → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let x10 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x11 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x3)
  let x12 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x11)
  let x13 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x5)
  let x14 : ¬ pos w.O w.H w.W := (fun bad => d228 w bad x4 x7 x13)
  let x15 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x14)
  let x16 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x9 bad)
  let x17 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x16 bad)
  let x18 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d216 w x17 x6 bad x13)
  let x19 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x13)
  let x20 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x0)
  let x21 : ¬ pos w.U w.W w.H := (fun bad => d365 w x5 bad x0 x8 x14 x11)
  let x22 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x21)
  let x23 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x20 bad x22 x15 x12 x19)
  let x24 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x23 bad)
  let x25 : pos w.T w.H w.U := Classical.byContradiction (fun bad => d209 w x24 bad x7 x9)
  let x26 : pos w.O w.H w.u := Classical.byContradiction (fun bad => d283 w x24 x18 x1 x14 x0 bad)
  let x27 : ¬ meet w.O w.u w.W w.H := (fun bad => d172 w bad x18 x26)
  let x28 : meet w.u w.T w.W w.H := Classical.byContradiction (fun bad => d179 w x27 bad)
  let x29 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d452 w bad x28 x25 x2 x3 x8)
  let x30 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x29 bad)
  let x31 : pos w.T w.H w.u := Classical.byContradiction (fun bad => d346 w x25 x29 x2 x4 x11 bad)
  let x32 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x30)
  let x33 : ¬ pos w.T w.e w.H := (fun bad => d180 w x10 x32 bad)
  d409 w x31 x32 x8 x6 x33

lemma d454 (w : Witness) : pos w.T w.W w.u → pos w.T w.H w.U → ¬ pos w.T w.u w.U → ¬ pos w.T w.U w.W → ¬ pos w.T w.H w.W → ¬ pos w.T w.u w.W → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x0 bad)
  let x9 : pos w.T w.H w.u := Classical.byContradiction (fun bad => d346 w x1 x0 x2 x4 x3 bad)
  let x10 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x8)
  let x11 : ¬ pos w.T w.e w.H := (fun bad => d180 w x7 x10 bad)
  d409 w x9 x10 x6 x5 x11

lemma d455 (w : Witness) : pos w.T w.h w.W → pos w.O w.U w.W → pos w.U w.h w.W → ¬ pos w.T w.W w.E → ¬ pos w.T w.h w.U → ¬ pos w.T w.E w.h → ¬ pos w.O w.T w.W → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x7 bad)
  let x9 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x8 bad)
  let x10 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x9 bad)
  let x11 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x10)
  let x12 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x11)
  let x13 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d332 w x12 x0 x6 x5 bad x3)
  let x14 : ¬ meet w.U w.T w.W w.h := (fun bad => d193 w bad x2 x0)
  let x15 : pos w.O w.U w.h := Classical.byContradiction (fun bad => d211 w x13 x4 bad x7)
  let x16 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x14)
  d187 w x16 x1 x15

lemma d456 (w : Witness) : pos w.T w.E w.W → ¬ pos w.T w.H w.W → pos w.O w.W w.T → pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x8 : ¬ pos w.T w.W w.e := (fun bad => d451 w bad x3 x4 x5)
  let x9 : ¬ pos w.u w.W w.e := (fun bad => d69 w x8 bad)
  let x10 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x9)
  let x11 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x12 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x11)
  let x13 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x2)
  let x14 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x10 x13 x12)
  let x15 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x14)
  let x16 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x10)
  let x17 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x9)
  let x18 : ¬ pos w.O w.H w.T := (fun bad => d2 w x3 bad)
  let x19 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x12)
  let x20 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x19 bad)
  let x21 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x20 bad)
  let x22 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x21 bad)
  let x23 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x22)
  let x24 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d40 w x0 bad)
  let x25 : ¬ pos w.T w.E w.h := (fun bad => d197 w x6 x0 bad)
  let x26 : ¬ pos w.T w.W w.h := (fun bad => d447 w bad x0)
  let x27 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d37 w bad x24)
  let x28 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x27)
  let x29 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d304 w x23 x27 x13 bad x19 x8)
  let x30 : ¬ pos w.U w.W w.E := (fun bad => d39 w x28 bad)
  let x31 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x0 x26 x28 x25)
  let x32 : ¬ pos w.T w.u w.U := (fun bad => d428 w x12 x2 x10 bad x28)
  let x33 : ¬ pos w.T w.U w.e := (fun bad => d14 w bad x29)
  let x34 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x30)
  let x35 : ¬ pos w.O w.h w.T := (fun bad => d314 w bad x27 x19 x26 x13 x31)
  let x36 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x27 bad x26 x31)
  let x37 : ¬ pos w.O w.u w.U := (fun bad => d203 w bad x32 x12 x19)
  let x38 : ¬ pos w.T w.h w.u := (fun bad => d350 w x27 bad x31 x10 x32 x26)
  let x39 : ¬ pos w.T w.e w.h := (fun bad => d342 w x2 bad x35 x8 x5 x26)
  let x40 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x35 x11)
  let x41 : ¬ pos w.u w.e w.h := (fun bad => d77 w x38 bad)
  let x42 : ¬ pos w.u w.W w.h := (fun bad => d255 w bad x26 x38 x10)
  let x43 : ¬ pos w.U w.e w.h := (fun bad => d244 w bad x39 x31 x33)
  let x44 : ¬ wall w.u w.e w.W w.h := (fun bad => d143 w bad x41)
  let x45 : ¬ wall w.W w.h w.u w.e := (fun bad => d146 w bad x42)
  let x46 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d165 w bad x43)
  let x47 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d453 w bad x37 x32 x27 x1 x2 x10 x18 x4 x19)
  let x48 : ¬ pos w.T w.h w.W := (fun bad => d455 w bad x47 x36 x34 x31 x25 x13 x19)
  let x49 : ¬ pos w.e w.h w.W := (fun bad => d267 w bad x48 x39 x8)
  let x50 : ¬ wall w.h w.W w.u w.e := (fun bad => d149 w bad x49)
  let x51 : block w.U w.W w.h w.u w.e := Classical.byContradiction (fun bad => d170 w x44 x17 x45 x50 x15 x40 x16 x7 x46 bad)
  let x52 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x51 bad)
  let x53 : pos w.U w.W w.e := Classical.byContradiction (fun bad => d167 w x51 bad)
  d418 w x32 x28 x53 x52

lemma d457 (w : Witness) : pos w.O w.U w.W → ¬ wall w.H w.W w.U w.E → ¬ pos w.U w.W w.E → pos w.O w.W w.E → ¬ block w.T w.U w.E w.W w.H → ¬ pos w.U w.E w.W → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x2)
  let x7 : ¬ pos w.O w.E w.W := (fun bad => d8 w bad x3)
  let x8 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d112 w bad x7)
  let x9 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x5)
  let x10 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d120 w bad x9)
  let x11 : ¬ wall w.U w.E w.W w.H := (fun bad => d103 w bad x5)
  let x12 : ¬ pos w.O w.W w.U := (fun bad => d4 w x0 bad)
  let x13 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d114 w bad x12)
  let x14 : ¬ wall w.W w.H w.U w.E := (fun bad => d421 w bad x12 x0 x3 x5 x2)
  d122 w x11 x6 x14 x1 x8 x13 x4 x10

lemma d458 (w : Witness) : ¬ pos w.T w.h w.W → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.W w.u → ¬ pos w.T w.W w.E → ¬ pos w.T w.E w.W → pos w.O w.W w.T → ¬ pos w.u w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x9 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x10 : ¬ pos w.U w.E w.W := (fun bad => d41 w x4 bad)
  let x11 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x10)
  let x12 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x6)
  let x13 : ¬ pos w.O w.u w.e := (fun bad => d55 w x7 bad)
  let x14 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x13)
  let x15 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x14)
  let x16 : ¬ pos w.T w.U w.u := (fun bad => d296 w x5 bad x15 x2 x14 x11)
  let x17 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x12 x11 x16)
  let x18 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d162 w bad x17)
  let x19 : ¬ pos w.u w.e w.W := (fun bad => d63 w x2 bad)
  let x20 : ¬ wall w.u w.e w.W w.h := (fun bad => d142 w bad x19)
  let x21 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x15 bad)
  let x22 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x21 bad)
  let x23 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x22 bad)
  let x24 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x23)
  let x25 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x24)
  let x26 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x5)
  let x27 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x25 x4 bad x26)
  let x28 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x12 x26 x14)
  let x29 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x28)
  let x30 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x12)
  let x31 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x6)
  let x32 : ¬ pos w.O w.h w.T := (fun bad => d441 w bad x0 x4 x27 x5 x7)
  let x33 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d233 w x5 x0 bad x32)
  let x34 : ¬ pos w.O w.h w.W := (fun bad => d231 w bad x0 x32 x26)
  let x35 : ¬ pos w.T w.u w.h := (fun bad => d326 w x5 bad x32 x2 x14 x0)
  let x36 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x32 x13)
  let x37 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x0 x35 x2)
  let x38 : ¬ wall w.h w.W w.u w.e := (fun bad => d148 w bad x37)
  let x39 : wall w.W w.h w.u w.e := Classical.byContradiction (fun bad => d170 w x20 x31 bad x38 x29 x36 x30 x8 x18 x1)
  let x40 : pos w.u w.W w.h := Classical.byContradiction (fun bad => d146 w x39 bad)
  let x41 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d373 w x5 x40 x28 bad x34 x12)
  let x42 : ¬ pos w.E w.W w.h := (fun bad => d199 w x9 x41 bad)
  let x43 : ¬ pos w.T w.h w.E := (fun bad => d262 w bad x42 x0 x3)
  let x44 : ¬ pos w.U w.h w.E := (fun bad => d48 w x43 bad)
  let x45 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x44)
  let x46 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d248 w x41 bad x45 x11)
  let x47 : ¬ meet w.O w.U w.W w.h := (fun bad => d189 w bad x33 x46)
  let x48 : ¬ meet w.U w.T w.W w.h := (fun bad => d192 w bad x46 x41)
  d196 w x47 x48

lemma d459 (w : Witness) : pos w.T w.h w.W → ¬ pos w.T w.E w.W → pos w.O w.W w.T → pos w.O w.T w.E → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x2)
  let x6 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x3 x1 bad x5)
  let x7 : ¬ pos w.T w.W w.h := (fun bad => d20 w bad x0)
  let x8 : ¬ pos w.E w.h w.W := (fun bad => d200 w x4 x0 bad)
  let x9 : ¬ pos w.T w.E w.h := (fun bad => d260 w bad x8 x7 x1)
  let x10 : ¬ pos w.O w.h w.T := (fun bad => d439 w bad x9 x6 x2 x3)
  d331 w x3 x0 x5 x9 x10 x1

lemma d460 (w : Witness) : ¬ pos w.T w.W w.E → ¬ pos w.T w.H w.W → pos w.O w.W w.T → pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x7 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x6)
  let x8 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x7)
  let x9 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x8 bad)
  let x10 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x9 bad)
  let x11 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x10 bad)
  let x12 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x11)
  let x13 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x12)
  let x14 : ¬ pos w.T w.E w.W := (fun bad => d456 w bad x1 x2 x3 x4 x5)
  let x15 : ¬ pos w.T w.h w.W := (fun bad => d459 w bad x14 x2 x13)
  let x16 : ¬ pos w.U w.E w.W := (fun bad => d41 w x14 bad)
  let x17 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x16)
  let x18 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x2)
  let x19 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x13 x14 bad x18)
  let x20 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d119 w bad x14)
  let x21 : ¬ pos w.O w.H w.T := (fun bad => d2 w x3 bad)
  let x22 : ¬ pos w.O w.H w.W := (fun bad => d228 w bad x1 x21 x18)
  let x23 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x22)
  let x24 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x18)
  let x25 : ¬ pos w.T w.W w.e := (fun bad => d451 w bad x3 x4 x5)
  let x26 : ¬ pos w.u w.W w.e := (fun bad => d69 w x25 bad)
  let x27 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x26)
  let x28 : ¬ pos w.U w.W w.E := (fun bad => d43 w x0 bad)
  let x29 : ¬ wall w.H w.W w.U w.E := (fun bad => d423 w x1 bad x17 x0)
  let x30 : ¬ pos w.T w.U w.W := (fun bad => d38 w bad x28)
  let x31 : ¬ pos w.O w.U w.W := (fun bad => d457 w bad x29 x28 x19 x20 x16)
  let x32 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x30)
  let x33 : ¬ pos w.T w.u w.U := (fun bad => d428 w x7 x2 x27 bad x30)
  let x34 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x31)
  let x35 : ¬ pos w.U w.W w.H := (fun bad => d365 w x2 bad x31 x4 x22 x30)
  let x36 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x35)
  let x37 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x34 bad x36 x23 x32 x24)
  let x38 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x37 bad)
  let x39 : pos w.T w.H w.U := Classical.byContradiction (fun bad => d209 w x38 bad x21 x8)
  let x40 : ¬ pos w.T w.W w.u := (fun bad => d454 w bad x39 x33 x30 x1 x27 x4)
  let x41 : ¬ pos w.U w.W w.u := (fun bad => d238 w bad x40 x30 x33)
  let x42 : block w.U w.W w.h w.u w.e := Classical.byContradiction (fun bad => d458 w x15 bad x40 x0 x14 x2 x26 x5)
  d166 w x42 x41

lemma d461 (w : Witness) : ¬ pos w.T w.H w.W → pos w.O w.W w.T → pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x6 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x7 : ¬ pos w.T w.W w.e := (fun bad => d451 w bad x2 x3 x4)
  let x8 : ¬ pos w.u w.W w.e := (fun bad => d69 w x7 bad)
  let x9 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x8)
  let x10 : ¬ pos w.O w.u w.e := (fun bad => d55 w x4 bad)
  let x11 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x10)
  let x12 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x1)
  let x13 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x9 x12 x11)
  let x14 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x13)
  let x15 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x9)
  let x16 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x8)
  let x17 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x11)
  let x18 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x17 bad)
  let x19 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x18 bad)
  let x20 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x19 bad)
  let x21 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x20)
  let x22 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x21)
  let x23 : ¬ pos w.T w.E w.W := (fun bad => d456 w bad x0 x1 x2 x3 x4)
  let x24 : ¬ pos w.U w.E w.W := (fun bad => d41 w x23 bad)
  let x25 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x22 x23 bad x12)
  let x26 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x24)
  let x27 : ¬ pos w.T w.h w.W := (fun bad => d459 w bad x23 x1 x22)
  let x28 : ¬ pos w.O w.h w.T := (fun bad => d441 w bad x27 x23 x25 x1 x4)
  let x29 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d233 w x1 x27 bad x28)
  let x30 : ¬ pos w.O w.h w.W := (fun bad => d231 w bad x27 x28 x12)
  let x31 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x28 x10)
  let x32 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d460 w bad x0 x1 x2 x3 x4)
  let x33 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d42 w x32 bad)
  let x34 : ¬ pos w.T w.h w.E := (fun bad => d198 w x5 x32 bad)
  let x35 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d39 w bad x33)
  let x36 : ¬ pos w.U w.h w.E := (fun bad => d48 w x34 bad)
  let x37 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x36)
  let x38 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x35 bad x27 x37)
  let x39 : ¬ pos w.U w.h w.W := (fun bad => d26 w x38 bad)
  let x40 : ¬ meet w.O w.U w.W w.h := (fun bad => d189 w bad x29 x38)
  let x41 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d196 w x40 bad)
  let x42 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d419 w bad x41)
  let x43 : ¬ pos w.T w.W w.h := (fun bad => d415 w bad x35 x41)
  let x44 : ¬ pos w.T w.h w.u := (fun bad => d325 w x1 bad x28 x9 x11 x43)
  let x45 : ¬ pos w.T w.e w.h := (fun bad => d342 w x1 bad x28 x7 x4 x43)
  let x46 : ¬ pos w.u w.W w.h := (fun bad => d373 w x1 bad x13 x43 x30 x9)
  let x47 : ¬ pos w.u w.e w.h := (fun bad => d77 w x44 bad)
  let x48 : ¬ pos w.e w.h w.W := (fun bad => d267 w bad x27 x45 x7)
  let x49 : ¬ wall w.W w.h w.u w.e := (fun bad => d146 w bad x46)
  let x50 : ¬ wall w.u w.e w.W w.h := (fun bad => d143 w bad x47)
  let x51 : ¬ wall w.h w.W w.u w.e := (fun bad => d149 w bad x48)
  let x52 : block w.U w.u w.e w.W w.h := Classical.byContradiction (fun bad => d170 w x50 x16 x49 x51 x14 x31 x15 x6 bad x42)
  let x53 : pos w.U w.u w.W := Classical.byContradiction (fun bad => d162 w x52 bad)
  let x54 : pos w.U w.e w.W := Classical.byContradiction (fun bad => d164 w x52 bad)
  let x55 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d440 w x52 x39 x35 bad)
  let x56 : ¬ pos w.U w.W w.e := (fun bad => d23 w x54 bad)
  let x57 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d296 w x1 x55 x17 bad x11 x26)
  let x58 : ¬ pos w.T w.e w.W := (fun bad => d388 w bad x53 x26 x8 x9 x56)
  let x59 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x57 bad)
  d67 w x58 x59

lemma d462 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.T w.W w.U → pos w.T w.e w.W → ¬ pos w.u w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x3)
  let x5 : pos w.U w.u w.W := Classical.byContradiction (fun bad => d162 w x0 bad)
  let x6 : pos w.U w.e w.W := Classical.byContradiction (fun bad => d164 w x0 bad)
  let x7 : pos w.U w.W w.e := Classical.byContradiction (fun bad => d388 w x2 x5 x1 x3 x4 bad)
  d23 w x6 x7

lemma d463 (w : Witness) : pos w.T w.W w.E → ¬ pos w.T w.u w.U → pos w.T w.h w.u → ¬ pos w.T w.h w.W → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x6 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d42 w x0 bad)
  let x7 : ¬ pos w.T w.h w.E := (fun bad => d198 w x5 x0 bad)
  let x8 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d39 w bad x6)
  let x9 : ¬ pos w.U w.h w.E := (fun bad => d48 w x7 bad)
  let x10 : pos w.T w.U w.h := Classical.byContradiction (fun bad => d348 w x8 x2 bad x4 x1 x3)
  d47 w x10 x9

lemma d464 (w : Witness) : pos w.U w.W w.h → pos w.T w.W w.h → pos w.O w.W w.h → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ meet w.O w.U w.W w.h := (fun bad => d189 w bad x2 x0)
  let x4 : ¬ meet w.U w.T w.W w.h := (fun bad => d192 w bad x0 x1)
  d196 w x3 x4

lemma d465 (w : Witness) : pos w.T w.W w.h → pos w.O w.W w.h → ¬ pos w.T w.W w.U → ¬ pos w.T w.h w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : ¬ pos w.E w.W w.h := (fun bad => d199 w x4 x0 bad)
  let x6 : ¬ pos w.U w.W w.h := (fun bad => d464 w bad x0 x1)
  let x7 : pos w.T w.U w.h := Classical.byContradiction (fun bad => d248 w x0 x6 bad x2)
  let x8 : pos w.U w.h w.E := Classical.byContradiction (fun bad => d47 w x7 bad)
  let x9 : pos w.T w.h w.E := Classical.byContradiction (fun bad => d48 w bad x8)
  let x10 : ¬ pos w.T w.W w.E := (fun bad => d198 w x4 bad x9)
  d262 w x9 x5 x3 x10

lemma d466 (w : Witness) : ¬ pos w.T w.U w.W → block w.U w.W w.h w.u w.e → pos w.O w.W w.T → ¬ pos w.T w.u w.W → ¬ pos w.O w.u w.T → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.U w.W w.e := Classical.byContradiction (fun bad => d167 w x1 bad)
  let x6 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x1 bad)
  let x7 : ¬ pos w.T w.u w.U := (fun bad => d428 w x4 x2 x3 bad x0)
  d418 w x7 x0 x5 x6

lemma d467 (w : Witness) : ¬ pos w.T w.E w.W → pos w.T w.e w.W → pos w.O w.W w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : ¬ pos w.u w.W w.e := (fun bad => d69 w x3 bad)
  let x8 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x7)
  let x9 : ¬ pos w.O w.u w.e := (fun bad => d55 w x4 bad)
  let x10 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x9)
  let x11 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x2)
  let x12 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x8 x11 x10)
  let x13 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x12)
  let x14 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x8)
  let x15 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x7)
  let x16 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x10)
  let x17 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x16 bad)
  let x18 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x17 bad)
  let x19 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x18 bad)
  let x20 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x19)
  let x21 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x20)
  let x22 : ¬ pos w.U w.E w.W := (fun bad => d41 w x0 bad)
  let x23 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x21 x0 bad x11)
  let x24 : ¬ pos w.T w.h w.W := (fun bad => d459 w bad x0 x2 x21)
  let x25 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x22)
  let x26 : ¬ pos w.O w.h w.T := (fun bad => d441 w bad x24 x0 x23 x2 x4)
  let x27 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d233 w x2 x24 bad x26)
  let x28 : ¬ pos w.O w.h w.W := (fun bad => d231 w bad x24 x26 x11)
  let x29 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x26 x9)
  let x30 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d462 w bad x25 x1 x7)
  let x31 : ¬ pos w.T w.W w.h := (fun bad => d465 w bad x27 x25 x24)
  let x32 : ¬ pos w.T w.h w.u := (fun bad => d325 w x2 bad x26 x8 x10 x31)
  let x33 : ¬ pos w.T w.e w.h := (fun bad => d342 w x2 bad x26 x3 x4 x31)
  let x34 : ¬ pos w.u w.W w.h := (fun bad => d373 w x2 bad x12 x31 x28 x8)
  let x35 : ¬ pos w.u w.e w.h := (fun bad => d77 w x32 bad)
  let x36 : ¬ pos w.e w.h w.W := (fun bad => d267 w bad x24 x33 x3)
  let x37 : ¬ wall w.W w.h w.u w.e := (fun bad => d146 w bad x34)
  let x38 : ¬ wall w.u w.e w.W w.h := (fun bad => d143 w bad x35)
  let x39 : ¬ wall w.h w.W w.u w.e := (fun bad => d149 w bad x36)
  let x40 : block w.U w.W w.h w.u w.e := Classical.byContradiction (fun bad => d170 w x38 x15 x37 x39 x13 x29 x14 x5 x30 bad)
  let x41 : ¬ meet w.U w.T w.W w.h := (fun bad => d419 w x40 bad)
  let x42 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x41)
  let x43 : ¬ pos w.U w.W w.h := (fun bad => d189 w x42 x27 bad)
  let x44 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d466 w bad x40 x2 x8 x10)
  let x45 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x44 bad)
  let x46 : pos w.T w.U w.h := Classical.byContradiction (fun bad => d249 w x44 x43 x24 bad)
  let x47 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x45)
  let x48 : pos w.U w.h w.E := Classical.byContradiction (fun bad => d47 w x46 bad)
  let x49 : ¬ pos w.T w.h w.E := (fun bad => d198 w x6 x47 bad)
  d48 w x49 x48

lemma d468 (w : Witness) : pos w.T w.e w.W → pos w.T w.H w.W → pos w.O w.W w.T → ¬ pos w.T w.W w.e → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x7 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x8 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x9 : ¬ pos w.e w.H w.W := (fun bad => d183 w x6 x1 bad)
  let x10 : ¬ pos w.u w.W w.e := (fun bad => d69 w x3 bad)
  let x11 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x10)
  let x12 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x13 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x12)
  let x14 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x2)
  let x15 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x11 x14 x13)
  let x16 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x15)
  let x17 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x13)
  let x18 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x17 bad)
  let x19 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x18 bad)
  let x20 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d216 w x19 x11 bad x14)
  let x21 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x14)
  let x22 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x11)
  let x23 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x10)
  let x24 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x18 bad)
  let x25 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x24 bad)
  let x26 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x25)
  let x27 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x0 bad)
  let x28 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d392 w x1 x27 x11 x9 x3 bad)
  let x29 : ¬ meet w.u w.T w.W w.H := (fun bad => d176 w bad x28 x1)
  let x30 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x29)
  let x31 : ¬ pos w.O w.H w.u := (fun bad => d172 w x30 x20 bad)
  let x32 : ¬ pos w.O w.H w.W := (fun bad => d422 w bad x20 x30)
  let x33 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x32)
  let x34 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d467 w bad x0 x2 x3 x5)
  let x35 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d40 w x34 bad)
  let x36 : ¬ pos w.T w.E w.h := (fun bad => d197 w x7 x34 bad)
  let x37 : ¬ pos w.T w.W w.h := (fun bad => d447 w bad x34)
  let x38 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d37 w bad x35)
  let x39 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x38)
  let x40 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d304 w x26 x38 x14 bad x17 x3)
  let x41 : ¬ pos w.U w.W w.E := (fun bad => d39 w x39 bad)
  let x42 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x39)
  let x43 : ¬ pos w.T w.u w.U := (fun bad => d428 w x13 x2 x11 bad x39)
  let x44 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d466 w x39 bad x2 x11 x13)
  let x45 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x34 x37 x39 x36)
  let x46 : ¬ pos w.T w.U w.e := (fun bad => d14 w bad x40)
  let x47 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x41)
  let x48 : ¬ pos w.O w.u w.U := (fun bad => d203 w bad x43 x13 x17)
  let x49 : ¬ pos w.O w.h w.T := (fun bad => d314 w bad x38 x17 x37 x14 x45)
  let x50 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x38 bad x37 x45)
  let x51 : ¬ pos w.T w.h w.u := (fun bad => d350 w x38 bad x45 x11 x43 x37)
  let x52 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x49 x12)
  let x53 : ¬ pos w.T w.e w.h := (fun bad => d342 w x2 bad x49 x3 x5 x37)
  let x54 : ¬ pos w.u w.e w.h := (fun bad => d77 w x51 bad)
  let x55 : ¬ pos w.u w.W w.h := (fun bad => d255 w bad x37 x51 x11)
  let x56 : ¬ pos w.U w.e w.h := (fun bad => d244 w bad x53 x45 x46)
  let x57 : ¬ wall w.u w.e w.W w.h := (fun bad => d143 w bad x54)
  let x58 : ¬ wall w.W w.h w.u w.e := (fun bad => d146 w bad x55)
  let x59 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d165 w bad x56)
  let x60 : wall w.h w.W w.u w.e := Classical.byContradiction (fun bad => d170 w x57 x23 x58 bad x16 x52 x22 x8 x59 x44)
  let x61 : pos w.e w.h w.W := Classical.byContradiction (fun bad => d149 w x60 bad)
  let x62 : pos w.T w.h w.W := Classical.byContradiction (fun bad => d267 w x61 bad x53 x3)
  let x63 : ¬ pos w.O w.U w.W := (fun bad => d455 w x62 bad x50 x47 x45 x36 x14 x17)
  let x64 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x63)
  let x65 : ¬ pos w.U w.W w.H := (fun bad => d365 w x2 bad x63 x4 x32 x39)
  let x66 : ¬ pos w.O w.H w.U := (fun bad => d283 w bad x20 x48 x32 x63 x31)
  let x67 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x65)
  let x68 : ¬ wall w.U w.O w.W w.H := (fun bad => d93 w bad x66)
  d102 w x64 x68 x67 x33 x42 x21

lemma d469 (w : Witness) : pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.u → pos w.O w.W w.T → ¬ pos w.u w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.U w.W w.E := (fun bad => d39 w x1 bad)
  let x7 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x6)
  let x8 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x9 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x8)
  let x10 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x4)
  let x11 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d466 w x1 bad x3 x10 x9)
  let x12 : ¬ pos w.T w.h w.W := (fun bad => d20 w x0 bad)
  let x13 : ¬ pos w.T w.E w.W := (fun bad => d447 w x0 bad)
  d458 w x12 x11 x2 x7 x13 x3 x4 x5

lemma d470 (w : Witness) : wall w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ pos w.T w.e w.W → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.u w.W w.h := Classical.byContradiction (fun bad => d146 w x0 bad)
  let x5 : pos w.e w.W w.h := Classical.byContradiction (fun bad => d147 w x0 bad)
  let x6 : pos w.T w.h w.u := Classical.byContradiction (fun bad => d255 w x4 x1 bad x3)
  let x7 : pos w.T w.h w.e := Classical.byContradiction (fun bad => d265 w x5 x1 bad x2)
  let x8 : pos w.u w.e w.h := Classical.byContradiction (fun bad => d76 w x6 bad)
  let x9 : pos w.u w.h w.e := Classical.byContradiction (fun bad => d80 w x7 bad)
  d27 w x8 x9

lemma d471 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.e w.W → pos w.O w.W w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : ¬ pos w.u w.W w.e := (fun bad => d69 w x4 bad)
  let x8 : ¬ pos w.u w.e w.W := (fun bad => d67 w x2 bad)
  let x9 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x8)
  let x10 : ¬ pos w.T w.W w.h := (fun bad => d469 w bad x1 x9 x3 x7 x5)
  let x11 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x12 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x11)
  let x13 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x12)
  let x14 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x13 bad)
  let x15 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x14 bad)
  let x16 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x7)
  let x17 : ¬ pos w.T w.u w.U := (fun bad => d428 w x12 x3 x16 bad x1)
  let x18 : ¬ pos w.T w.U w.e := (fun bad => d399 w x15 bad x5 x17 x13)
  let x19 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x3)
  let x20 : pos w.U w.e w.W := Classical.byContradiction (fun bad => d164 w x0 bad)
  let x21 : pos w.U w.e w.h := Classical.byContradiction (fun bad => d165 w x0 bad)
  let x22 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d242 w x20 x2 bad x18)
  let x23 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x22 bad)
  let x24 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x23)
  let x25 : ¬ pos w.T w.E w.h := (fun bad => d197 w x6 x24 bad)
  let x26 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x24 x10 x1 x25)
  let x27 : ¬ pos w.O w.h w.T := (fun bad => d314 w bad x22 x13 x10 x19 x26)
  let x28 : pos w.T w.e w.h := Classical.byContradiction (fun bad => d244 w x21 bad x26 x18)
  d342 w x3 x28 x27 x4 x5 x10

lemma d472 (w : Witness) : pos w.O w.W w.e → ¬ pos w.T w.e w.W → pos w.T w.H w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x6 : ¬ pos w.e w.H w.W := (fun bad => d183 w x5 x2 bad)
  let x7 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d380 w x0 x2 bad x4 x3 x6)
  let x8 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d378 w x0 x2 bad x1 x3 x6)
  d11 w x7 x8

lemma d473 (w : Witness) : ¬ pos w.T w.U w.W → ¬ pos w.T w.e w.W → pos w.T w.H w.W → pos w.O w.W w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x7 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x3)
  let x8 : ¬ pos w.O w.W w.e := (fun bad => d472 w bad x1 x2 x7 x4)
  let x9 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d155 w bad x8)
  let x10 : ¬ pos w.u w.e w.W := (fun bad => d67 w x1 bad)
  let x11 : ¬ wall w.u w.e w.W w.h := (fun bad => d142 w bad x10)
  let x12 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x10)
  let x13 : ¬ pos w.u w.W w.e := (fun bad => d69 w x4 bad)
  let x14 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x13)
  let x15 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x16 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x15)
  let x17 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x14 x7 x16)
  let x18 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x17)
  let x19 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x14)
  let x20 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x13)
  let x21 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d466 w x0 bad x3 x14 x16)
  let x22 : ¬ pos w.T w.W w.h := (fun bad => d469 w bad x0 x12 x3 x13 x5)
  let x23 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d471 w bad x0 x1 x3 x4 x5)
  let x24 : ¬ pos w.e w.h w.W := (fun bad => d424 w x2 bad x22 x4 x1)
  let x25 : ¬ wall w.W w.h w.u w.e := (fun bad => d470 w bad x22 x1 x14)
  let x26 : ¬ wall w.h w.W w.u w.e := (fun bad => d149 w bad x24)
  d170 w x11 x20 x25 x26 x18 x9 x19 x6 x23 x21

lemma d474 (w : Witness) : pos w.O w.W w.T → pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x6 : ¬ pos w.T w.W w.e := (fun bad => d451 w bad x1 x2 x3)
  let x7 : ¬ pos w.u w.W w.e := (fun bad => d69 w x6 bad)
  let x8 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x7)
  let x9 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x8)
  let x10 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x7)
  let x11 : ¬ pos w.O w.u w.e := (fun bad => d55 w x3 bad)
  let x12 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x11)
  let x13 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x12)
  let x14 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x13 bad)
  let x15 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x14 bad)
  let x16 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x15 bad)
  let x17 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x16)
  let x18 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x17)
  let x19 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x14 bad)
  let x20 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x0)
  let x21 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x8 x20 x12)
  let x22 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x21)
  let x23 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d461 w bad x0 x1 x2 x3)
  let x24 : ¬ pos w.T w.e w.W := (fun bad => d468 w bad x23 x0 x6 x2 x3)
  let x25 : ¬ pos w.u w.e w.W := (fun bad => d67 w x24 bad)
  let x26 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x25)
  let x27 : ¬ wall w.u w.e w.W w.h := (fun bad => d142 w bad x25)
  let x28 : ¬ pos w.O w.W w.e := (fun bad => d472 w bad x24 x23 x20 x6)
  let x29 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d155 w bad x28)
  let x30 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d473 w bad x24 x23 x0 x6 x3)
  let x31 : ¬ pos w.T w.W w.U := (fun bad => d15 w x30 bad)
  let x32 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x30 bad)
  let x33 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d305 w x17 x30 x20 bad x13 x24)
  let x34 : ¬ pos w.U w.E w.W := (fun bad => d37 w x31 bad)
  let x35 : ¬ pos w.T w.U w.u := (fun bad => d296 w x0 bad x13 x26 x12 x31)
  let x36 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x32)
  let x37 : pos w.T w.u w.U := Classical.byContradiction (fun bad => d399 w x19 x33 x3 bad x13)
  let x38 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x34)
  let x39 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x8 x31 x35)
  let x40 : ¬ pos w.T w.h w.E := (fun bad => d198 w x4 x36 bad)
  let x41 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x18 x38 bad x20)
  let x42 : ¬ pos w.T w.h w.W := (fun bad => d459 w bad x38 x0 x18)
  let x43 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d162 w bad x39)
  let x44 : ¬ pos w.U w.h w.E := (fun bad => d48 w x40 bad)
  let x45 : ¬ pos w.O w.h w.T := (fun bad => d441 w bad x42 x38 x41 x0 x3)
  let x46 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x44)
  let x47 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d233 w x0 x42 bad x45)
  let x48 : ¬ pos w.T w.u w.h := (fun bad => d326 w x0 bad x45 x26 x12 x42)
  let x49 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d416 w x37 x46 bad)
  let x50 : ¬ pos w.T w.W w.h := (fun bad => d465 w bad x47 x31 x42)
  let x51 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x42 x48 x26)
  let x52 : ¬ wall w.W w.h w.u w.e := (fun bad => d470 w bad x50 x24 x8)
  let x53 : ¬ wall w.h w.W w.u w.e := (fun bad => d148 w bad x51)
  d170 w x27 x10 x52 x53 x22 x29 x9 x5 x43 x49

lemma d475 (w : Witness) : pos w.T w.U w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.e w.W → ¬ pos w.O w.W w.T → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.u w.e w.W := (fun bad => d67 w x2 bad)
  let x6 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x5)
  let x7 : ¬ pos w.O w.u w.e := (fun bad => d55 w x4 bad)
  let x8 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x7)
  let x9 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x8)
  let x10 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x9 bad)
  let x11 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x10 bad)
  let x12 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x11 bad)
  let x13 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x12)
  let x14 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x10 bad)
  let x15 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d294 w x14 x0 x3 bad x9 x6)
  let x16 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d305 w x13 x0 x1 bad x9 x2)
  let x17 : ¬ pos w.T w.u w.U := (fun bad => d13 w x15 bad)
  d399 w x14 x16 x4 x17 x9

lemma d476 (w : Witness) : ¬ pos w.T w.W w.h → ¬ block w.U w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ block w.O w.u w.e w.W w.h → ¬ pos w.T w.e w.W → pos w.T w.H w.W → ¬ block w.O w.W w.h w.u w.e → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x9 : ¬ pos w.u w.e w.W := (fun bad => d67 w x4 bad)
  let x10 : ¬ wall w.u w.e w.W w.h := (fun bad => d142 w bad x9)
  let x11 : ¬ pos w.u w.W w.e := (fun bad => d69 w x7 bad)
  let x12 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x11)
  let x13 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x12)
  let x14 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x11)
  let x15 : ¬ pos w.e w.h w.W := (fun bad => d424 w x5 bad x0 x7 x4)
  let x16 : ¬ wall w.W w.h w.u w.e := (fun bad => d470 w bad x0 x4 x12)
  let x17 : ¬ wall w.h w.W w.u w.e := (fun bad => d149 w bad x15)
  d170 w x10 x14 x16 x17 x3 x6 x13 x8 x1 x2

lemma d477 (w : Witness) : pos w.T w.U w.e → ¬ pos w.T w.U w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.e w.W → pos w.T w.H w.W → ¬ block w.O w.W w.h w.u w.e → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x9 : ¬ pos w.U w.W w.E := (fun bad => d39 w x1 bad)
  let x10 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x9)
  let x11 : ¬ pos w.u w.W w.e := (fun bad => d69 w x6 bad)
  let x12 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x11)
  let x13 : ¬ pos w.O w.u w.e := (fun bad => d55 w x7 bad)
  let x14 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x13)
  let x15 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x12 x2 x14)
  let x16 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x15)
  let x17 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x14)
  let x18 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x17 bad)
  let x19 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x18 bad)
  let x20 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x19 bad)
  let x21 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x20)
  let x22 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x18 bad)
  let x23 : ¬ pos w.T w.e w.U := (fun bad => d14 w x0 bad)
  let x24 : pos w.T w.u w.U := Classical.byContradiction (fun bad => d399 w x22 x0 x7 bad x17)
  let x25 : ¬ pos w.U w.W w.e := (fun bad => d243 w bad x6 x1 x23)
  let x26 : ¬ pos w.T w.W w.U := (fun bad => d304 w x21 bad x2 x23 x17 x6)
  let x27 : ¬ pos w.T w.U w.u := (fun bad => d13 w bad x24)
  let x28 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d167 w bad x25)
  let x29 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x12 x26 x27)
  let x30 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d162 w bad x29)
  let x31 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d476 w bad x30 x28 x16 x3 x4 x5 x6)
  let x32 : ¬ pos w.T w.h w.W := (fun bad => d20 w x31 bad)
  let x33 : ¬ pos w.E w.W w.h := (fun bad => d199 w x8 x31 bad)
  let x34 : ¬ pos w.O w.W w.h := (fun bad => d465 w x31 bad x26 x32)
  let x35 : ¬ pos w.T w.h w.E := (fun bad => d262 w bad x33 x32 x10)
  let x36 : ¬ pos w.O w.T w.h := (fun bad => d232 w bad x32 x34 x2)
  let x37 : ¬ pos w.U w.h w.E := (fun bad => d48 w x35 bad)
  let x38 : pos w.T w.U w.h := Classical.byContradiction (fun bad => d310 w x18 x31 x2 bad x36 x26)
  d47 w x38 x37

lemma d478 (w : Witness) : ¬ pos w.T w.e w.W → pos w.T w.H w.W → pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : ¬ pos w.e w.H w.W := (fun bad => d183 w x5 x1 bad)
  let x8 : ¬ pos w.O w.u w.e := (fun bad => d55 w x4 bad)
  let x9 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x8)
  let x10 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x9)
  let x11 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x10 bad)
  let x12 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x11 bad)
  let x13 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x12 bad)
  let x14 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x13)
  let x15 : ¬ pos w.T w.W w.e := (fun bad => d451 w bad x2 x3 x4)
  let x16 : ¬ pos w.O w.W w.T := (fun bad => d474 w bad x2 x3 x4)
  let x17 : pos w.O w.e w.W := Classical.byContradiction (fun bad => d224 w x14 x15 bad x16)
  let x18 : ¬ pos w.O w.W w.e := (fun bad => d9 w x17 bad)
  let x19 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d155 w bad x18)
  let x20 : ¬ pos w.u w.W w.e := (fun bad => d69 w x15 bad)
  let x21 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x20)
  let x22 : ¬ pos w.O w.H w.T := (fun bad => d2 w x2 bad)
  let x23 : ¬ pos w.u w.e w.W := (fun bad => d67 w x0 bad)
  let x24 : pos w.T w.H w.e := Classical.byContradiction (fun bad => d263 w x1 x7 bad x0)
  let x25 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x23)
  let x26 : ¬ pos w.O w.T w.W := (fun bad => d337 w bad x24 x22 x15 x4 x3)
  let x27 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x21 x26 x9)
  let x28 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x27)
  let x29 : ¬ pos w.T w.U w.W := (fun bad => d475 w bad x26 x0 x16 x4)
  let x30 : ¬ pos w.U w.W w.E := (fun bad => d39 w x29 bad)
  let x31 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x30)
  let x32 : ¬ pos w.T w.U w.e := (fun bad => d477 w bad x29 x26 x0 x1 x19 x15 x4)
  let x33 : ¬ pos w.U w.e w.u := (fun bad => d61 w x32 bad)
  let x34 : ¬ pos w.T w.W w.U := (fun bad => d303 w x14 bad x16 x32 x10 x15)
  let x35 : ¬ pos w.T w.u w.U := (fun bad => d59 w bad x33)
  let x36 : ¬ pos w.U w.e w.W := (fun bad => d242 w bad x0 x34 x32)
  let x37 : ¬ pos w.U w.W w.u := (fun bad => d238 w bad x25 x29 x35)
  let x38 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d164 w bad x36)
  let x39 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d166 w bad x37)
  let x40 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d476 w bad x38 x39 x28 x0 x1 x19 x15)
  let x41 : ¬ pos w.T w.h w.W := (fun bad => d20 w x40 bad)
  let x42 : ¬ pos w.E w.W w.h := (fun bad => d199 w x6 x40 bad)
  let x43 : ¬ pos w.O w.W w.h := (fun bad => d465 w x40 bad x34 x41)
  let x44 : ¬ pos w.T w.h w.E := (fun bad => d262 w bad x42 x41 x31)
  let x45 : ¬ pos w.O w.T w.h := (fun bad => d232 w bad x41 x43 x26)
  let x46 : ¬ pos w.U w.h w.E := (fun bad => d48 w x44 bad)
  let x47 : pos w.T w.U w.h := Classical.byContradiction (fun bad => d310 w x11 x40 x26 bad x45 x34)
  d47 w x47 x46

lemma d479 (w : Witness) : pos w.O w.T w.W → pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.O w.u w.e := (fun bad => d55 w x3 bad)
  let x6 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x5)
  let x7 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x6)
  let x8 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x7 bad)
  let x9 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x8 bad)
  let x10 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x9 bad)
  let x11 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x10)
  let x12 : ¬ pos w.T w.W w.e := (fun bad => d451 w bad x1 x2 x3)
  let x13 : ¬ pos w.O w.W w.T := (fun bad => d474 w bad x1 x2 x3)
  let x14 : pos w.O w.e w.W := Classical.byContradiction (fun bad => d224 w x11 x12 bad x13)
  let x15 : ¬ pos w.O w.H w.T := (fun bad => d2 w x1 bad)
  let x16 : ¬ pos w.T w.H w.e := (fun bad => d432 w bad x0 x3 x15 x2)
  let x17 : ¬ pos w.O w.e w.H := (fun bad => d184 w x4 x0 x1 x14 bad)
  d226 w x1 x16 x17 x3

lemma d480 (w : Witness) : pos w.T w.H w.W → pos w.u w.H w.W → ¬ pos w.u w.W w.H → pos w.O w.W w.u → ¬ pos w.O w.W w.T → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d370 w x3 x0 bad x5 x4 x2)
  let x7 : ¬ meet w.u w.T w.W w.H := (fun bad => d176 w bad x1 x0)
  let x8 : ¬ meet w.O w.u w.W w.H := (fun bad => d422 w x6 x3 bad)
  d179 w x8 x7

lemma d481 (w : Witness) : pos w.T w.W w.h → ¬ pos w.O w.T w.W → pos w.O w.U w.T → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : ¬ pos w.T w.h w.W := (fun bad => d20 w x0 bad)
  let x5 : ¬ pos w.E w.W w.h := (fun bad => d199 w x3 x0 bad)
  let x6 : ¬ pos w.T w.E w.W := (fun bad => d447 w x0 bad)
  let x7 : ¬ pos w.U w.E w.W := (fun bad => d41 w x6 bad)
  let x8 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x7)
  let x9 : ¬ pos w.O w.W w.h := (fun bad => d465 w x0 bad x8 x4)
  let x10 : ¬ pos w.O w.T w.h := (fun bad => d232 w bad x4 x9 x1)
  let x11 : pos w.T w.U w.h := Classical.byContradiction (fun bad => d310 w x2 x0 x1 bad x10 x8)
  let x12 : pos w.U w.h w.E := Classical.byContradiction (fun bad => d47 w x11 bad)
  let x13 : pos w.T w.h w.E := Classical.byContradiction (fun bad => d48 w bad x12)
  let x14 : ¬ pos w.T w.W w.E := (fun bad => d198 w x3 bad x13)
  d262 w x13 x5 x4 x14

lemma d482 (w : Witness) : ¬ pos w.T w.W w.E → pos w.O w.W w.E → pos w.O w.U w.W → ¬ pos w.T w.W w.U → ¬ pos w.T w.H w.W → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.U w.E w.W := (fun bad => d37 w x3 bad)
  let x6 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x5)
  let x7 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d119 w bad x6)
  let x8 : ¬ pos w.U w.W w.E := (fun bad => d43 w x0 bad)
  let x9 : ¬ wall w.H w.W w.U w.E := (fun bad => d423 w x4 bad x3 x0)
  d457 w x2 x9 x8 x1 x7 x5

lemma d483 (w : Witness) : ¬ pos w.T w.h w.u → ¬ pos w.T w.h w.W → ¬ block w.U w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ block w.O w.W w.h w.u w.e → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x9 : ¬ pos w.u w.W w.e := (fun bad => d69 w x7 bad)
  let x10 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x9)
  let x11 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d158 w bad x10)
  let x12 : ¬ wall w.e w.u w.W w.h := (fun bad => d144 w bad x9)
  let x13 : ¬ pos w.u w.e w.h := (fun bad => d77 w x0 bad)
  let x14 : ¬ pos w.u w.W w.h := (fun bad => d255 w bad x4 x0 x10)
  let x15 : ¬ pos w.T w.e w.h := (fun bad => d79 w bad x13)
  let x16 : ¬ wall w.u w.e w.W w.h := (fun bad => d143 w bad x13)
  let x17 : ¬ wall w.W w.h w.u w.e := (fun bad => d146 w bad x14)
  let x18 : ¬ pos w.e w.h w.W := (fun bad => d267 w bad x1 x15 x7)
  let x19 : wall w.h w.W w.u w.e := Classical.byContradiction (fun bad => d170 w x16 x12 x17 bad x5 x6 x11 x8 x2 x3)
  d149 w x19 x18

lemma d484 (w : Witness) : ¬ pos w.T w.h w.W → pos w.T w.W w.E → ¬ block w.U w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ block w.O w.W w.h w.u w.e → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x9 : ¬ pos w.T w.h w.E := (fun bad => d198 w x8 x1 bad)
  let x10 : ¬ pos w.U w.h w.E := (fun bad => d48 w x9 bad)
  let x11 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x10)
  let x12 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d42 w x1 bad)
  let x13 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d39 w bad x12)
  let x14 : ¬ pos w.u w.W w.e := (fun bad => d69 w x7 bad)
  let x15 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x14)
  let x16 : pos w.T w.h w.u := Classical.byContradiction (fun bad => d483 w bad x0 x2 x3 x4 x5 x6 x7)
  let x17 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d347 w x13 x16 x11 x15 bad x4)
  let x18 : pos w.T w.u w.U := Classical.byContradiction (fun bad => d463 w x1 bad x16 x0 x15)
  d13 w x17 x18

lemma d485 (w : Witness) : ¬ pos w.T w.W w.U → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.H w.W → pos w.T w.e w.W → ¬ pos w.O w.T w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x9 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x7)
  let x10 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x9)
  let x11 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x10 bad)
  let x12 : ¬ pos w.T w.W w.h := (fun bad => d481 w bad x4 x11)
  let x13 : ¬ pos w.u w.W w.e := (fun bad => d69 w x6 bad)
  let x14 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x13)
  let x15 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x14 x4 x9)
  let x16 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x15)
  let x17 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x11 bad)
  let x18 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x17 bad)
  let x19 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x18)
  let x20 : pos w.O w.e w.W := Classical.byContradiction (fun bad => d224 w x19 x6 bad x5)
  let x21 : ¬ pos w.O w.W w.e := (fun bad => d9 w x20 bad)
  let x22 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d155 w bad x21)
  let x23 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x19)
  let x24 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x7)
  let x25 : ¬ pos w.U w.E w.W := (fun bad => d37 w x0 bad)
  let x26 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x11 x0 bad x5)
  let x27 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d462 w bad x0 x3 x13)
  let x28 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x25)
  let x29 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d268 w x23 x26 x4 x24 x10 bad)
  let x30 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d482 w bad x29 x26 x0 x2)
  let x31 : ¬ pos w.T w.h w.E := (fun bad => d198 w x8 x30 bad)
  let x32 : pos w.T w.h w.W := Classical.byContradiction (fun bad => d484 w bad x30 x27 x1 x12 x16 x22 x6)
  d437 w x32 x31 x28

lemma d486 (w : Witness) : pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.O w.W w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.U → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x4 bad)
  let x6 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x5 bad)
  let x7 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x6 bad)
  let x8 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x7)
  let x9 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d303 w x8 x0 x2 bad x4 x3)
  let x10 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d304 w x8 x0 x1 bad x4 x3)
  d14 w x9 x10

lemma d487 (w : Witness) : pos w.T w.e w.W → pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x6 : ¬ pos w.O w.T w.W := (fun bad => d479 w bad x1 x2 x3)
  let x7 : ¬ pos w.O w.u w.e := (fun bad => d55 w x3 bad)
  let x8 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x7)
  let x9 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x8)
  let x10 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x7)
  let x11 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x9 bad)
  let x12 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x11 bad)
  let x13 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x12 bad)
  let x14 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x13)
  let x15 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x14)
  let x16 : ¬ pos w.O w.W w.T := (fun bad => d474 w bad x1 x2 x3)
  let x17 : ¬ pos w.T w.W w.e := (fun bad => d451 w bad x1 x2 x3)
  let x18 : ¬ pos w.T w.W w.U := (fun bad => d486 w bad x6 x16 x17 x9)
  let x19 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x11 x18 bad x16)
  let x20 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d268 w x15 x19 x6 x10 x9 bad)
  let x21 : ¬ pos w.U w.E w.W := (fun bad => d37 w x18 bad)
  let x22 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x21)
  let x23 : ¬ pos w.u w.W w.e := (fun bad => d69 w x17 bad)
  let x24 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x23)
  let x25 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x11 bad)
  let x26 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d216 w x25 x24 bad x6)
  let x27 : ¬ pos w.T w.e w.H := (fun bad => d180 w x4 x0 bad)
  let x28 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d403 w x25 x0 x3 bad x16)
  let x29 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x0 x2 x24 x27)
  let x30 : ¬ pos w.u w.W w.H := (fun bad => d250 w bad x2 x29 x24)
  let x31 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d251 w x28 bad x2 x29)
  let x32 : ¬ pos w.T w.H w.W := (fun bad => d480 w bad x31 x30 x26 x16 x24)
  let x33 : block w.U w.W w.h w.u w.e := Classical.byContradiction (fun bad => d485 w x18 bad x32 x0 x6 x16 x17 x7)
  let x34 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x33 bad)
  let x35 : pos w.U w.h w.u := Classical.byContradiction (fun bad => d168 w x33 bad)
  let x36 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d482 w bad x20 x19 x18 x32)
  let x37 : ¬ pos w.U w.u w.W := (fun bad => d21 w bad x34)
  let x38 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d42 w x36 bad)
  let x39 : ¬ pos w.T w.h w.E := (fun bad => d198 w x5 x36 bad)
  let x40 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d39 w bad x38)
  let x41 : ¬ pos w.U w.h w.E := (fun bad => d48 w x39 bad)
  let x42 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x39 x22)
  let x43 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x41)
  let x44 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x40 bad x42 x43)
  let x45 : ¬ pos w.T w.u w.U := (fun bad => d416 w bad x43 x33)
  let x46 : ¬ pos w.U w.h w.W := (fun bad => d26 w x44 bad)
  d361 w x40 x35 x43 x37 x45 x46

lemma d488 (w : Witness) : pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.O w.u w.e := (fun bad => d55 w x2 bad)
  let x4 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x3)
  let x5 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x4)
  let x6 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x5 bad)
  let x7 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x6 bad)
  let x8 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x7 bad)
  let x9 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x8)
  let x10 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x9)
  let x11 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x3)
  let x12 : ¬ pos w.T w.W w.e := (fun bad => d451 w bad x0 x1 x2)
  let x13 : ¬ pos w.O w.W w.T := (fun bad => d474 w bad x0 x1 x2)
  let x14 : ¬ pos w.O w.T w.W := (fun bad => d479 w bad x0 x1 x2)
  let x15 : ¬ pos w.T w.W w.U := (fun bad => d486 w bad x14 x13 x12 x5)
  let x16 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x6 x15 bad x13)
  let x17 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d268 w x10 x16 x14 x11 x5 bad)
  let x18 : ¬ pos w.T w.e w.W := (fun bad => d487 w bad x0 x1 x2)
  let x19 : ¬ pos w.T w.H w.W := (fun bad => d478 w x18 bad x0 x1 x2)
  let x20 : ¬ pos w.T w.U w.W := (fun bad => d475 w bad x14 x18 x13 x2)
  let x21 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d482 w bad x17 x16 x15 x19)
  let x22 : ¬ pos w.U w.W w.E := (fun bad => d39 w x20 bad)
  d42 w x21 x22

lemma d489 (w : Witness) : ¬ pos w.O w.W w.T → ¬ pos w.T w.H w.W → ¬ pos w.T w.e w.W → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x7 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x6)
  let x8 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x7)
  let x9 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x8 bad)
  let x10 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x9 bad)
  let x11 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x10 bad)
  let x12 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x11)
  let x13 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x12)
  let x14 : ¬ pos w.U w.E w.W := (fun bad => d37 w x3 bad)
  let x15 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x14)
  let x16 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x13 x15 bad x4)
  let x17 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x9 x3 bad x0)
  let x18 : ¬ pos w.T w.U w.W := (fun bad => d475 w bad x4 x2 x0 x5)
  let x19 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d482 w bad x16 x17 x3 x1)
  let x20 : ¬ pos w.U w.W w.E := (fun bad => d39 w x18 bad)
  d42 w x19 x20

lemma d490 (w : Witness) : pos w.O w.W w.T → ¬ pos w.T w.W w.u → ¬ block w.O w.u w.e w.W w.h → ¬ pos w.T w.u w.W → ¬ pos w.T w.W w.e → pos w.O w.W w.E → ¬ pos w.T w.W w.U → ¬ pos w.T w.W w.h → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x10 : ¬ pos w.U w.E w.W := (fun bad => d37 w x6 bad)
  let x11 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x10)
  let x12 : ¬ pos w.O w.u w.e := (fun bad => d55 w x8 bad)
  let x13 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x12)
  let x14 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x13)
  let x15 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x14 bad)
  let x16 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x15 bad)
  let x17 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x16 bad)
  let x18 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x17)
  let x19 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x18)
  let x20 : ¬ pos w.T w.U w.u := (fun bad => d296 w x0 bad x14 x1 x13 x6)
  let x21 : ¬ pos w.T w.h w.W := (fun bad => d459 w bad x11 x0 x19)
  let x22 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x3 x6 x20)
  let x23 : ¬ pos w.O w.h w.T := (fun bad => d441 w bad x21 x11 x5 x0 x8)
  let x24 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d162 w bad x22)
  let x25 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x23 x12)
  let x26 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d233 w x0 x21 bad x23)
  let x27 : ¬ pos w.T w.h w.u := (fun bad => d325 w x0 bad x23 x3 x13 x7)
  let x28 : block w.U w.W w.h w.u w.e := Classical.byContradiction (fun bad => d483 w x27 x21 x24 bad x7 x2 x25 x4)
  let x29 : ¬ meet w.U w.T w.W w.h := (fun bad => d419 w x28 bad)
  let x30 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d466 w bad x28 x0 x3 x13)
  let x31 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x29)
  let x32 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x30 bad)
  let x33 : ¬ pos w.U w.W w.h := (fun bad => d189 w x31 x26 bad)
  let x34 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x32)
  let x35 : pos w.T w.U w.h := Classical.byContradiction (fun bad => d249 w x30 x33 x21 bad)
  let x36 : ¬ pos w.T w.h w.E := (fun bad => d198 w x9 x34 bad)
  let x37 : pos w.U w.h w.E := Classical.byContradiction (fun bad => d47 w x35 bad)
  d48 w x36 x37

lemma d491 (w : Witness) : ¬ pos w.T w.e w.W → ¬ pos w.T w.W w.e → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.O w.u w.e := (fun bad => d55 w x4 bad)
  let x6 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x5)
  let x7 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x6)
  let x8 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x7 bad)
  let x9 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x8 bad)
  let x10 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x9 bad)
  let x11 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x10)
  let x12 : ¬ pos w.T w.u w.W := (fun bad => d406 w x11 bad x3 x6 x1)
  let x13 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x12 x3 x6)
  let x14 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x13)
  let x15 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x11)
  let x16 : ¬ pos w.U w.E w.W := (fun bad => d37 w x2 bad)
  let x17 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x16)
  let x18 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x15 x17 bad x3)
  let x19 : ¬ pos w.T w.W w.h := (fun bad => d481 w bad x3 x8)
  let x20 : ¬ pos w.u w.e w.W := (fun bad => d67 w x0 bad)
  let x21 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x20)
  let x22 : ¬ pos w.O w.W w.T := (fun bad => d490 w bad x21 x14 x12 x1 x18 x2 x19 x4)
  let x23 : pos w.O w.e w.W := Classical.byContradiction (fun bad => d224 w x11 x1 bad x22)
  let x24 : ¬ pos w.T w.U w.W := (fun bad => d475 w bad x3 x0 x22 x4)
  let x25 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d489 w x22 bad x0 x2 x3 x4)
  let x26 : ¬ pos w.O w.W w.e := (fun bad => d9 w x23 bad)
  let x27 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d155 w bad x26)
  let x28 : ¬ pos w.T w.U w.e := (fun bad => d477 w bad x24 x3 x0 x25 x27 x1 x4)
  let x29 : ¬ pos w.U w.e w.u := (fun bad => d61 w x28 bad)
  let x30 : ¬ pos w.U w.e w.W := (fun bad => d242 w bad x0 x2 x28)
  let x31 : ¬ pos w.T w.u w.U := (fun bad => d59 w bad x29)
  let x32 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d164 w bad x30)
  let x33 : ¬ pos w.U w.W w.u := (fun bad => d238 w bad x21 x24 x31)
  let x34 : block w.U w.W w.h w.u w.e := Classical.byContradiction (fun bad => d476 w x19 x32 bad x14 x0 x25 x27 x1)
  d166 w x34 x33

lemma d492 (w : Witness) : ¬ pos w.T w.W w.e → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : ¬ pos w.O w.u w.e := (fun bad => d55 w x4 bad)
  let x8 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x7)
  let x9 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x8)
  let x10 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x9 bad)
  let x11 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x10 bad)
  let x12 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x11 bad)
  let x13 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x12)
  let x14 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x13)
  let x15 : ¬ pos w.U w.E w.W := (fun bad => d37 w x1 bad)
  let x16 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x15)
  let x17 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x14 x16 bad x2)
  let x18 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x10 bad)
  let x19 : ¬ pos w.T w.u w.W := (fun bad => d406 w x13 bad x2 x8 x0)
  let x20 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d216 w x18 x19 bad x2)
  let x21 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d491 w bad x0 x1 x2 x4)
  let x22 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x21 bad)
  let x23 : ¬ pos w.T w.e w.H := (fun bad => d180 w x5 x21 bad)
  let x24 : ¬ pos w.O w.W w.T := (fun bad => d467 w x16 x21 bad x0 x4)
  let x25 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d63 w bad x22)
  let x26 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x21 x3 x19 x23)
  let x27 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x10 x1 bad x24)
  let x28 : ¬ pos w.u w.W w.H := (fun bad => d250 w bad x3 x26 x19)
  let x29 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d251 w x25 bad x3 x26)
  let x30 : ¬ pos w.T w.H w.W := (fun bad => d480 w bad x29 x28 x20 x24 x19)
  let x31 : block w.U w.W w.h w.u w.e := Classical.byContradiction (fun bad => d485 w x1 bad x30 x21 x2 x24 x0 x7)
  let x32 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d482 w bad x17 x27 x1 x30)
  let x33 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x31 bad)
  let x34 : pos w.U w.h w.u := Classical.byContradiction (fun bad => d168 w x31 bad)
  let x35 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d42 w x32 bad)
  let x36 : ¬ pos w.T w.h w.E := (fun bad => d198 w x6 x32 bad)
  let x37 : ¬ pos w.U w.u w.W := (fun bad => d21 w bad x33)
  let x38 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d39 w bad x35)
  let x39 : ¬ pos w.U w.h w.E := (fun bad => d48 w x36 bad)
  let x40 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x36 x16)
  let x41 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x39)
  let x42 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x38 bad x40 x41)
  let x43 : ¬ pos w.T w.u w.U := (fun bad => d416 w bad x41 x31)
  let x44 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d361 w x38 x34 x41 x37 x43 bad)
  d26 w x42 x44

lemma d493 (w : Witness) : pos w.T w.U w.W → ¬ wall w.W w.h w.u w.e → ¬ block w.O w.u w.e w.W w.h → ¬ wall w.h w.W w.u w.e → ¬ wall w.e w.u w.W w.h → ¬ block w.O w.W w.h w.u w.e → ¬ wall w.u w.e w.W w.h → pos w.O w.W w.T → ¬ block w.T w.u w.e w.W w.h → pos w.T w.u w.W → ¬ pos w.T w.W w.U → ¬ pos w.O w.u w.T → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  let x12 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x13 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x14 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x11)
  let x15 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x14 bad)
  let x16 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x15 bad)
  let x17 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x16 bad)
  let x18 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x17)
  let x19 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x18)
  let x20 : ¬ pos w.U w.E w.W := (fun bad => d37 w x10 bad)
  let x21 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x20)
  let x22 : ¬ pos w.T w.h w.W := (fun bad => d459 w bad x21 x7 x19)
  let x23 : ¬ pos w.T w.W w.u := (fun bad => d17 w x9 bad)
  let x24 : ¬ pos w.T w.U w.u := (fun bad => d296 w x7 bad x14 x23 x11 x10)
  let x25 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x0 bad)
  let x26 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x25)
  let x27 : ¬ pos w.T w.h w.E := (fun bad => d198 w x12 x26 bad)
  let x28 : ¬ pos w.U w.h w.E := (fun bad => d48 w x27 bad)
  let x29 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x28)
  let x30 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d414 w x11 x7 x29 x10 x9 bad)
  let x31 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x0 bad x22 x29)
  let x32 : block w.U w.u w.e w.W w.h := Classical.byContradiction (fun bad => d170 w x6 x4 x1 x3 x2 x5 x8 x13 bad x30)
  let x33 : ¬ pos w.U w.h w.W := (fun bad => d26 w x31 bad)
  d440 w x32 x33 x0 x24

lemma d494 (w : Witness) : ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ block w.T w.W w.h w.u w.e := (fun bad => d411 w bad)
  let x5 : ¬ pos w.O w.u w.e := (fun bad => d55 w x3 bad)
  let x6 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x5)
  let x7 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x6)
  let x8 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x7 bad)
  let x9 : ¬ pos w.T w.W w.h := (fun bad => d481 w bad x1 x8)
  let x10 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x8 bad)
  let x11 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x10 bad)
  let x12 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x11)
  let x13 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x12)
  let x14 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x8 bad)
  let x15 : ¬ pos w.U w.E w.W := (fun bad => d37 w x0 bad)
  let x16 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x15)
  let x17 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d221 w x13 x16 bad x1)
  let x18 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d492 w bad x0 x1 x2 x3)
  let x19 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x18)
  let x20 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x18 bad)
  let x21 : ¬ pos w.T w.H w.W := (fun bad => d434 w bad x18)
  let x22 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d404 w x14 x18 x3 bad x1)
  let x23 : ¬ pos w.u w.e w.W := (fun bad => d67 w x19 bad)
  let x24 : ¬ block w.T w.u w.e w.W w.h := (fun bad => d159 w bad x19)
  let x25 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d489 w bad x21 x19 x0 x1 x3)
  let x26 : ¬ pos w.T w.W w.u := (fun bad => d17 w x22 bad)
  let x27 : ¬ wall w.u w.e w.W w.h := (fun bad => d142 w bad x23)
  let x28 : ¬ pos w.T w.U w.u := (fun bad => d296 w x25 bad x7 x26 x6 x0)
  let x29 : ¬ pos w.T w.h w.W := (fun bad => d459 w bad x16 x25 x13)
  let x30 : ¬ pos w.O w.h w.T := (fun bad => d441 w bad x29 x16 x17 x25 x3)
  let x31 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x30 x5)
  let x32 : ¬ pos w.T w.u w.h := (fun bad => d326 w x25 bad x30 x26 x6 x29)
  let x33 : ¬ pos w.u w.h w.e := (fun bad => d78 w x32 bad)
  let x34 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x29 x32 x26)
  let x35 : ¬ wall w.e w.u w.W w.h := (fun bad => d145 w bad x33)
  let x36 : ¬ wall w.h w.W w.u w.e := (fun bad => d148 w bad x34)
  let x37 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d444 w bad x34 x33 x20 x5)
  let x38 : ¬ pos w.e w.W w.h := (fun bad => d394 w x22 bad x19 x34 x9 x23)
  let x39 : ¬ wall w.W w.h w.u w.e := (fun bad => d147 w bad x38)
  let x40 : ¬ pos w.T w.U w.W := (fun bad => d493 w bad x39 x37 x36 x35 x31 x27 x25 x24 x22 x0 x6)
  let x41 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d446 w bad x40 x18)
  let x42 : ¬ pos w.T w.h w.U := (fun bad => d311 w x25 bad x30 x40 x7 x29)
  let x43 : block w.U w.u w.e w.W w.h := Classical.byContradiction (fun bad => d170 w x27 x35 x39 x36 x37 x31 x24 x4 bad x41)
  let x44 : ¬ pos w.U w.u w.h := (fun bad => d241 w bad x32 x42 x28)
  d163 w x43 x44

lemma d495 (w : Witness) : ¬ pos w.O w.H w.T → pos w.T w.W w.e → pos w.O w.W w.T → ¬ pos w.T w.H w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : ¬ pos w.O w.H w.W := (fun bad => d228 w bad x3 x0 x4)
  d450 w x7 x2 x1 x0 x5 x6

lemma d496 (w : Witness) : pos w.T w.W w.e → pos w.O w.W w.T → ¬ pos w.T w.H w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x7 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d494 w bad x3 x4 x5)
  let x8 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x7)
  let x9 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x10 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x9)
  let x11 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x10)
  let x12 : ¬ pos w.T w.H w.e := (fun bad => d181 w x6 x0 bad)
  let x13 : pos w.O w.H w.T := Classical.byContradiction (fun bad => d495 w bad x0 x1 x2 x3 x4 x5)
  let x14 : pos w.T w.H w.U := Classical.byContradiction (fun bad => d309 w x13 x7 x11 x4 x3 bad)
  let x15 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d354 w x14 x0 bad x4 x8 x12)
  let x16 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d355 w x14 x0 bad x2 x8 x12)
  d14 w x15 x16

lemma d497 (w : Witness) : pos w.O w.W w.T → ¬ pos w.T w.H w.W → ¬ pos w.T w.e w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : ¬ pos w.u w.e w.W := (fun bad => d67 w x2 bad)
  let x8 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x7)
  let x9 : ¬ pos w.O w.u w.e := (fun bad => d55 w x5 bad)
  let x10 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x9)
  let x11 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x10)
  let x12 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x11 bad)
  let x13 : ¬ pos w.T w.W w.h := (fun bad => d481 w bad x3 x12)
  let x14 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d494 w bad x3 x4 x5)
  let x15 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x14)
  let x16 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x14 bad)
  let x17 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x16)
  let x18 : ¬ pos w.T w.E w.h := (fun bad => d197 w x6 x17 bad)
  let x19 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x17 x13 x15 x18)
  let x20 : ¬ pos w.O w.h w.T := (fun bad => d314 w bad x14 x11 x13 x3 x19)
  let x21 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d442 w bad x20 x9)
  let x22 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x14 bad x13 x19)
  let x23 : ¬ pos w.U w.W w.E := (fun bad => d39 w x15 bad)
  let x24 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x23)
  let x25 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x15)
  let x26 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x3)
  let x27 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x12 bad)
  let x28 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x27 bad)
  let x29 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x28)
  let x30 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x12 bad)
  let x31 : ¬ pos w.T w.W w.e := (fun bad => d496 w bad x0 x1 x3 x4 x5)
  let x32 : ¬ pos w.T w.u w.W := (fun bad => d406 w x29 bad x3 x10 x31)
  let x33 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d471 w bad x15 x2 x0 x31 x5)
  let x34 : ¬ pos w.O w.u w.W := (fun bad => d215 w bad x32 x3 x10)
  let x35 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d216 w x30 x32 bad x3)
  let x36 : ¬ pos w.T w.u w.U := (fun bad => d428 w x10 x0 x32 bad x15)
  let x37 : ¬ pos w.T w.h w.u := (fun bad => d350 w x14 bad x19 x32 x36 x13)
  let x38 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d466 w x15 bad x0 x32 x10)
  let x39 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x34)
  let x40 : ¬ pos w.O w.u w.U := (fun bad => d203 w bad x36 x10 x11)
  let x41 : pos w.T w.h w.W := Classical.byContradiction (fun bad => d483 w x37 bad x33 x38 x13 x39 x21 x31)
  let x42 : ¬ pos w.O w.U w.W := (fun bad => d455 w x41 bad x22 x24 x19 x18 x3 x11)
  let x43 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x42)
  let x44 : pos w.O w.H w.T := Classical.byContradiction (fun bad => d453 w x42 x40 x36 x14 x1 x0 x32 bad x4 x11)
  let x45 : pos w.T w.H w.U := Classical.byContradiction (fun bad => d309 w x44 x14 x11 x4 x3 bad)
  let x46 : ¬ meet w.u w.T w.W w.H := (fun bad => d452 w x8 bad x45 x36 x14 x4)
  let x47 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x46)
  let x48 : ¬ pos w.O w.H w.u := (fun bad => d172 w x47 x35 bad)
  let x49 : ¬ pos w.O w.H w.W := (fun bad => d422 w bad x35 x47)
  let x50 : ¬ pos w.O w.H w.U := (fun bad => d283 w bad x35 x40 x49 x42 x48)
  let x51 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x49)
  let x52 : ¬ pos w.U w.W w.H := (fun bad => d365 w x0 bad x42 x4 x49 x15)
  let x53 : ¬ wall w.U w.O w.W w.H := (fun bad => d93 w bad x50)
  let x54 : wall w.W w.H w.O w.U := Classical.byContradiction (fun bad => d102 w x43 x53 bad x51 x25 x26)
  d95 w x54 x52

lemma d498 (w : Witness) : pos w.T w.H w.U → pos w.T w.W w.e → ¬ pos w.T w.H w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.H → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x6 : ¬ pos w.T w.H w.e := (fun bad => d181 w x5 x1 bad)
  let x7 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d354 w x0 x1 bad x4 x3 x6)
  let x8 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d355 w x0 x1 bad x2 x3 x6)
  d14 w x7 x8

lemma d499 (w : Witness) : ¬ pos w.T w.H w.W → ¬ pos w.T w.e w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d494 w bad x2 x3 x4)
  let x6 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x5)
  let x7 : ¬ pos w.U w.W w.E := (fun bad => d39 w x6 bad)
  let x8 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x7)
  let x9 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d121 w bad x8)
  let x10 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x7)
  let x11 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d118 w bad x6)
  let x12 : ¬ pos w.O w.T w.H := (fun bad => d488 w bad x3 x4)
  let x13 : ¬ pos w.O w.u w.e := (fun bad => d55 w x4 bad)
  let x14 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x13)
  let x15 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x14)
  let x16 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x15 bad)
  let x17 : ¬ pos w.O w.E w.T := (fun bad => d86 w bad x4)
  let x18 : ¬ pos w.O w.W w.T := (fun bad => d497 w bad x0 x1 x2 x3 x4)
  let x19 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d486 w x5 x2 x18 bad x15)
  let x20 : ¬ pos w.T w.H w.U := (fun bad => d498 w bad x19 x0 x6 x3)
  let x21 : ¬ pos w.U w.E w.H := (fun bad => d44 w x20 bad)
  let x22 : ¬ pos w.T w.E w.H := (fun bad => d401 w x16 bad x17 x20 x12)
  let x23 : ¬ pos w.U w.W w.H := (fun bad => d245 w bad x3 x20 x6)
  let x24 : ¬ pos w.O w.H w.T := (fun bad => d309 w bad x5 x15 x3 x2 x20)
  let x25 : ¬ wall w.U w.E w.W w.H := (fun bad => d104 w bad x21)
  let x26 : ¬ pos w.O w.E w.H := (fun bad => d222 w bad x22 x12 x17)
  let x27 : ¬ pos w.E w.H w.W := (fun bad => d258 w bad x0 x22 x8)
  let x28 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x23)
  let x29 : ¬ pos w.O w.H w.U := (fun bad => d209 w bad x20 x24 x15)
  let x30 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d113 w bad x26)
  let x31 : ¬ wall w.H w.W w.U w.E := (fun bad => d110 w bad x27)
  let x32 : block w.O w.W w.H w.U w.E := Classical.byContradiction (fun bad => d122 w x25 x10 x28 x31 x30 bad x11 x9)
  d116 w x32 x29

lemma d500 (w : Witness) : ¬ pos w.T w.e w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d494 w bad x1 x2 x3)
  let x5 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x4)
  let x6 : ¬ pos w.O w.u w.e := (fun bad => d55 w x3 bad)
  let x7 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x6)
  let x8 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x7)
  let x9 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d499 w bad x0 x1 x2 x3)
  let x10 : ¬ pos w.T w.W w.e := (fun bad => d434 w x9 bad)
  let x11 : ¬ pos w.O w.W w.T := (fun bad => d473 w x5 x0 x9 bad x10 x3)
  d486 w x4 x1 x11 x10 x8

lemma d501 (w : Witness) : ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.O w.T w.H := (fun bad => d488 w bad x1 x2)
  let x4 : ¬ pos w.O w.u w.e := (fun bad => d55 w x2 bad)
  let x5 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x4)
  let x6 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x5)
  let x7 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x6 bad)
  let x8 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x7 bad)
  let x9 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x8 bad)
  let x10 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x9)
  let x11 : ¬ pos w.O w.E w.T := (fun bad => d86 w bad x2)
  let x12 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d494 w bad x0 x1 x2)
  let x13 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x12)
  let x14 : ¬ pos w.U w.W w.E := (fun bad => d39 w x13 bad)
  let x15 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d118 w bad x13)
  let x16 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x14)
  let x17 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x14)
  let x18 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d121 w bad x16)
  let x19 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d500 w bad x0 x1 x2)
  let x20 : ¬ pos w.T w.W w.e := (fun bad => d18 w x19 bad)
  let x21 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x19 bad)
  let x22 : ¬ pos w.T w.u w.W := (fun bad => d406 w x10 bad x0 x5 x20)
  let x23 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d486 w x12 x0 bad x20 x6)
  let x24 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d63 w bad x21)
  let x25 : ¬ pos w.T w.u w.U := (fun bad => d428 w x5 x23 x22 bad x13)
  let x26 : ¬ pos w.T w.H w.W := (fun bad => d468 w x19 bad x23 x20 x1 x2)
  let x27 : ¬ pos w.T w.H w.U := (fun bad => d454 w x24 bad x25 x13 x26 x22 x1)
  let x28 : ¬ pos w.U w.E w.H := (fun bad => d44 w x27 bad)
  let x29 : ¬ pos w.T w.E w.H := (fun bad => d401 w x7 bad x11 x27 x3)
  let x30 : ¬ pos w.U w.W w.H := (fun bad => d245 w bad x1 x27 x13)
  let x31 : ¬ pos w.O w.H w.T := (fun bad => d309 w bad x12 x6 x1 x0 x27)
  let x32 : ¬ wall w.U w.E w.W w.H := (fun bad => d104 w bad x28)
  let x33 : ¬ pos w.O w.E w.H := (fun bad => d222 w bad x29 x3 x11)
  let x34 : ¬ pos w.E w.H w.W := (fun bad => d258 w bad x26 x29 x16)
  let x35 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x30)
  let x36 : ¬ pos w.O w.H w.U := (fun bad => d209 w bad x27 x31 x6)
  let x37 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d113 w bad x33)
  let x38 : ¬ wall w.H w.W w.U w.E := (fun bad => d110 w bad x34)
  let x39 : block w.O w.W w.H w.U w.E := Classical.byContradiction (fun bad => d122 w x32 x17 x35 x38 x37 bad x15 x18)
  d116 w x39 x36

lemma d502 (w : Witness) : block w.O w.W w.H w.U w.E → ¬ pos w.O w.W w.T → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x2)
  let x4 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x3)
  let x5 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x4 bad)
  let x6 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x5 bad)
  let x7 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x6 bad)
  let x8 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x7)
  let x9 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x8)
  let x10 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x2)
  let x11 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d114 w x0 bad)
  let x12 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d115 w x0 bad)
  let x13 : pos w.O w.E w.W := Classical.byContradiction (fun bad => d269 w x9 x11 x1 x10 x4 bad)
  d8 w x13 x12

lemma d503 (w : Witness) : pos w.u w.H w.W → pos w.T w.H w.W → pos w.O w.H w.W → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ meet w.u w.T w.W w.H := (fun bad => d176 w bad x0 x1)
  let x4 : ¬ meet w.O w.u w.W w.H := (fun bad => d174 w bad x2 x0)
  d179 w x4 x3

lemma d504 (w : Witness) : pos w.T w.H w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x4 : ¬ pos w.O w.T w.H := (fun bad => d488 w bad x1 x2)
  let x5 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d501 w bad x1 x2)
  let x6 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d230 w x5 x1 bad x4)
  let x7 : ¬ pos w.O w.W w.T := (fun bad => d1 w x5 bad)
  let x8 : ¬ pos w.O w.u w.e := (fun bad => d55 w x2 bad)
  let x9 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x8)
  let x10 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x9)
  let x11 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x10 bad)
  let x12 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x11 bad)
  let x13 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x12 bad)
  let x14 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x13)
  let x15 : ¬ pos w.e w.H w.W := (fun bad => d183 w x3 x0 bad)
  let x16 : ¬ pos w.T w.W w.e := (fun bad => d434 w x0 bad)
  let x17 : ¬ pos w.T w.u w.W := (fun bad => d405 w x14 bad x7 x9 x16)
  let x18 : ¬ pos w.u w.H w.W := (fun bad => d503 w bad x0 x6)
  let x19 : ¬ pos w.u w.e w.W := (fun bad => d392 w x0 bad x17 x15 x16 x18)
  let x20 : ¬ pos w.T w.e w.W := (fun bad => d66 w bad x19)
  let x21 : ¬ pos w.T w.H w.e := (fun bad => d339 w x5 bad x4 x20 x2 x1)
  d263 w x0 x15 x21 x20

lemma d505 (w : Witness) : ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.T w.H w.W := (fun bad => d504 w bad x1 x2)
  let x4 : ¬ pos w.O w.u w.e := (fun bad => d55 w x2 bad)
  let x5 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d501 w bad x1 x2)
  let x6 : ¬ pos w.O w.W w.T := (fun bad => d1 w x5 bad)
  let x7 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d502 w bad x6 x4)
  let x8 : ¬ pos w.O w.T w.H := (fun bad => d488 w bad x1 x2)
  let x9 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x4)
  let x10 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x9)
  let x11 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x10 bad)
  let x12 : ¬ pos w.O w.E w.T := (fun bad => d86 w bad x2)
  let x13 : ¬ pos w.U w.W w.E := (fun bad => d39 w x0 bad)
  let x14 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d118 w bad x0)
  let x15 : ¬ pos w.T w.H w.U := (fun bad => d308 w x5 bad x8 x0 x10 x1)
  let x16 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x13)
  let x17 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x13)
  let x18 : ¬ pos w.U w.E w.H := (fun bad => d44 w x15 bad)
  let x19 : ¬ pos w.T w.E w.H := (fun bad => d401 w x11 bad x12 x15 x8)
  let x20 : ¬ pos w.U w.W w.H := (fun bad => d245 w bad x1 x15 x0)
  let x21 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d121 w bad x16)
  let x22 : ¬ wall w.U w.E w.W w.H := (fun bad => d104 w bad x18)
  let x23 : ¬ pos w.O w.E w.H := (fun bad => d222 w bad x19 x8 x12)
  let x24 : ¬ pos w.E w.H w.W := (fun bad => d258 w bad x3 x19 x16)
  let x25 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x20)
  let x26 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d113 w bad x23)
  let x27 : ¬ wall w.H w.W w.U w.E := (fun bad => d110 w bad x24)
  d122 w x22 x17 x25 x27 x26 x7 x14 x21

lemma d506 (w : Witness) : ¬ pos w.T w.W w.H → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 =>
  let x2 : ¬ pos w.O w.u w.e := (fun bad => d55 w x1 bad)
  let x3 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x2)
  let x4 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x3)
  let x5 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x4 bad)
  let x6 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x2)
  let x7 : ¬ pos w.O w.E w.T := (fun bad => d86 w bad x1)
  let x8 : ¬ pos w.O w.T w.H := (fun bad => d488 w bad x0 x1)
  let x9 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d501 w bad x0 x1)
  let x10 : ¬ pos w.O w.W w.T := (fun bad => d1 w x9 bad)
  let x11 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x10)
  let x12 : ¬ pos w.O w.W w.H := (fun bad => d229 w bad x0 x8 x10)
  let x13 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x12)
  let x14 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d502 w bad x10 x2)
  let x15 : ¬ pos w.T w.H w.W := (fun bad => d504 w bad x0 x1)
  let x16 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d505 w bad x0 x1)
  let x17 : ¬ pos w.T w.W w.U := (fun bad => d15 w x16 bad)
  let x18 : ¬ pos w.U w.E w.W := (fun bad => d37 w x17 bad)
  let x19 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x17)
  let x20 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d120 w bad x17)
  let x21 : ¬ pos w.T w.U w.H := (fun bad => d307 w x9 bad x8 x17 x4 x15)
  let x22 : ¬ pos w.O w.W w.U := (fun bad => d205 w bad x17 x10 x4)
  let x23 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x18)
  let x24 : ¬ wall w.U w.E w.W w.H := (fun bad => d103 w bad x18)
  let x25 : ¬ pos w.U w.H w.E := (fun bad => d45 w x21 bad)
  let x26 : ¬ pos w.U w.H w.W := (fun bad => d246 w bad x15 x21 x17)
  let x27 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x22)
  let x28 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d119 w bad x23)
  let x29 : ¬ pos w.T w.H w.E := (fun bad => d330 w x9 bad x8 x23 x7 x15)
  let x30 : ¬ wall w.E w.U w.W w.H := (fun bad => d106 w bad x25)
  let x31 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x26)
  let x32 : ¬ wall w.H w.W w.U w.E := (fun bad => d109 w bad x26)
  let x33 : ¬ pos w.E w.W w.H := (fun bad => d257 w bad x0 x29 x23)
  let x34 : wall w.O w.U w.W w.H := Classical.byContradiction (fun bad => d102 w bad x27 x13 x31 x11 x19)
  let x35 : ¬ wall w.W w.H w.U w.E := (fun bad => d108 w bad x33)
  let x36 : pos w.O w.U w.H := Classical.byContradiction (fun bad => d91 w x34 bad)
  let x37 : block w.O w.U w.E w.W w.H := Classical.byContradiction (fun bad => d122 w x24 x30 x35 x32 bad x14 x28 x20)
  let x38 : ¬ pos w.O w.H w.U := (fun bad => d5 w x36 bad)
  let x39 : pos w.O w.E w.H := Classical.byContradiction (fun bad => d113 w x37 bad)
  d271 w x5 x39 x7 x38 x8 x6

lemma d507 (w : Witness) : ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.H → pos w.O w.T w.W → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d506 w bad x3)
  let x6 : ¬ pos w.e w.W w.H := (fun bad => d182 w x4 x5 bad)
  let x7 : ¬ pos w.T w.H w.W := (fun bad => d19 w x5 bad)
  let x8 : ¬ pos w.T w.e w.H := (fun bad => d338 w x2 bad x1 x0 x3 x7)
  d264 w x5 x6 x8 x0

lemma d508 (w : Witness) : ¬ pos w.T w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ block w.O w.W w.h w.u w.e → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.h w.W → pos w.T w.U w.W → ¬ block w.U w.u w.e w.W w.h → ¬ pos w.T w.u w.U → ¬ pos w.T w.W w.u → pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let x10 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x11 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x5 bad)
  let x12 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x11)
  let x13 : ¬ pos w.T w.h w.E := (fun bad => d198 w x10 x12 bad)
  let x14 : ¬ pos w.U w.h w.E := (fun bad => d48 w x13 bad)
  let x15 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x14)
  let x16 : ¬ pos w.T w.u w.h := (fun bad => d349 w x5 bad x15 x8 x7 x0)
  d438 w x16 x6 x2 x0 x1 x4 x3 x9

lemma d509 (w : Witness) : pos w.O w.W w.u → ¬ pos w.O w.W w.H → meet w.O w.u w.W w.H → ¬ pos w.u w.H w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.O w.H w.u := Classical.byContradiction (fun bad => d235 w x0 x3 x1 bad)
  d172 w x2 x0 x4

lemma d510 (w : Witness) : pos w.T w.W w.h → pos w.T w.U w.W → ¬ pos w.O w.W w.u → ¬ pos w.T w.W w.u → ¬ pos w.T w.W w.U → pos w.O w.T w.W → ¬ pos w.O w.u w.T → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x8 : ¬ pos w.U w.E w.W := (fun bad => d37 w x4 bad)
  let x9 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x8)
  let x10 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x1 bad)
  let x11 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x10)
  let x12 : ¬ pos w.T w.h w.E := (fun bad => d198 w x7 x11 bad)
  let x13 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x12 x9)
  let x14 : ¬ wall w.u w.O w.W w.h := (fun bad => d125 w bad x2)
  let x15 : ¬ pos w.O w.W w.T := (fun bad => d1 w x5 bad)
  let x16 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x6)
  let x17 : ¬ pos w.O w.W w.U := (fun bad => d205 w bad x4 x15 x16)
  let x18 : ¬ block w.U w.O w.u w.W w.h := (fun bad => d135 w bad x17)
  let x19 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x16 bad)
  let x20 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x19 x4 bad x15)
  let x21 : ¬ block w.T w.O w.u w.W w.h := (fun bad => d131 w bad x15)
  let x22 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x0 x1 bad)
  let x23 : ¬ pos w.O w.W w.h := (fun bad => d465 w x0 bad x4 x13)
  let x24 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x22)
  let x25 : ¬ wall w.W w.h w.O w.u := (fun bad => d127 w bad x23)
  let x26 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d412 w bad x24)
  let x27 : ¬ pos w.O w.U w.h := (fun bad => d187 w x24 x20 bad)
  let x28 : ¬ pos w.O w.T w.h := (fun bad => d274 w bad x20 x16 x23 x15 x27)
  let x29 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d134 w bad x28)
  let x30 : ¬ pos w.u w.h w.W := (fun bad => d372 w x5 bad x2 x13 x23 x3)
  let x31 : ¬ pos w.O w.u w.h := (fun bad => d279 w x5 bad x28 x2 x6 x23)
  let x32 : ¬ wall w.h w.W w.O w.u := (fun bad => d130 w bad x30)
  let x33 : ¬ wall w.O w.u w.W w.h := (fun bad => d124 w bad x31)
  d141 w x33 x14 x25 x32 x21 x29 x18 x26

lemma d511 (w : Witness) : pos w.T w.U w.W → ¬ pos w.O w.W w.u → ¬ block w.U w.u w.e w.W w.h → ¬ pos w.T w.u w.U → ¬ pos w.T w.W w.u → pos w.T w.W w.e → ¬ pos w.T w.W w.U → pos w.O w.T w.W → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x10 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d154 w bad x1)
  let x11 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x5 bad)
  let x12 : ¬ pos w.U w.E w.W := (fun bad => d37 w x6 bad)
  let x13 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x12)
  let x14 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x8)
  let x15 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x0 bad)
  let x16 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x15)
  let x17 : ¬ pos w.T w.h w.E := (fun bad => d198 w x9 x16 bad)
  let x18 : ¬ pos w.U w.h w.E := (fun bad => d48 w x17 bad)
  let x19 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x17 x13)
  let x20 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x18)
  let x21 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x0 bad x19 x20)
  let x22 : ¬ pos w.U w.h w.W := (fun bad => d26 w x21 bad)
  let x23 : ¬ pos w.T w.W w.h := (fun bad => d510 w bad x0 x1 x4 x6 x7 x14)
  let x24 : ¬ pos w.T w.u w.h := (fun bad => d349 w x0 bad x20 x4 x3 x23)
  let x25 : ¬ pos w.u w.h w.e := (fun bad => d78 w x24 bad)
  let x26 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x19 x24 x4)
  let x27 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d444 w bad x26 x25 x11 x8)
  let x28 : block w.U w.W w.h w.u w.e := Classical.byContradiction (fun bad => d508 w x23 x27 x10 bad x19 x0 x2 x3 x4 x5)
  let x29 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x28 bad)
  let x30 : pos w.U w.h w.u := Classical.byContradiction (fun bad => d168 w x28 bad)
  let x31 : ¬ pos w.U w.u w.W := (fun bad => d21 w bad x29)
  d361 w x0 x30 x20 x31 x3 x22

lemma d512 (w : Witness) : ¬ pos w.T w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ pos w.T w.h w.W → ¬ block w.U w.W w.h w.u w.e → ¬ block w.O w.W w.h w.u w.e → ¬ block w.U w.u w.e w.W w.h → ¬ pos w.T w.W w.u → pos w.T w.W w.e → ¬ pos w.T w.W w.U → pos w.O w.T w.W → ¬ pos w.O w.u w.T → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  let x11 : ¬ pos w.O w.W w.T := (fun bad => d1 w x9 bad)
  let x12 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x10)
  let x13 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x12 bad)
  let x14 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x13 x8 bad x11)
  let x15 : pos w.T w.u w.h := Classical.byContradiction (fun bad => d438 w bad x5 x4 x0 x1 x2 x3 x7)
  let x16 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d328 w x9 x15 bad x6 x10 x0)
  let x17 : ¬ pos w.O w.h w.T := (fun bad => d3 w x16 bad)
  let x18 : ¬ meet w.O w.U w.W w.h := (fun bad => d425 w x12 x16 x9 x8 x0 bad)
  let x19 : ¬ pos w.T w.h w.U := (fun bad => d312 w x9 bad x17 x8 x12 x0)
  let x20 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d196 w x18 bad)
  let x21 : pos w.O w.U w.h := Classical.byContradiction (fun bad => d211 w x16 x19 bad x12)
  d194 w x20 x14 x21 x9 x16

lemma d513 (w : Witness) : pos w.T w.W w.h → ¬ pos w.T w.h w.W → ¬ wall w.h w.W w.O w.u → ¬ block w.U w.W w.h w.O w.u → ¬ pos w.T w.W w.E → ¬ pos w.O w.W w.u → ¬ pos w.T w.W w.U → pos w.O w.T w.W → ¬ pos w.O w.u w.T → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x10 : ¬ wall w.u w.O w.W w.h := (fun bad => d125 w bad x5)
  let x11 : ¬ pos w.O w.W w.T := (fun bad => d1 w x7 bad)
  let x12 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x8)
  let x13 : ¬ pos w.O w.W w.U := (fun bad => d205 w bad x6 x11 x12)
  let x14 : ¬ block w.U w.O w.u w.W w.h := (fun bad => d135 w bad x13)
  let x15 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x12 bad)
  let x16 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x15 x6 bad x11)
  let x17 : ¬ block w.T w.O w.u w.W w.h := (fun bad => d131 w bad x11)
  let x18 : ¬ pos w.E w.W w.h := (fun bad => d199 w x9 x0 bad)
  let x19 : ¬ pos w.O w.W w.h := (fun bad => d465 w x0 bad x6 x1)
  let x20 : ¬ pos w.T w.h w.E := (fun bad => d262 w bad x18 x1 x4)
  let x21 : ¬ wall w.W w.h w.O w.u := (fun bad => d127 w bad x19)
  let x22 : ¬ pos w.U w.h w.E := (fun bad => d48 w x20 bad)
  let x23 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x22)
  let x24 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d248 w x0 bad x23 x6)
  let x25 : ¬ meet w.U w.T w.W w.h := (fun bad => d192 w bad x24 x0)
  let x26 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x25)
  let x27 : ¬ pos w.O w.U w.h := (fun bad => d187 w x26 x16 bad)
  let x28 : ¬ pos w.O w.T w.h := (fun bad => d274 w bad x16 x12 x19 x11 x27)
  let x29 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d134 w bad x28)
  let x30 : ¬ pos w.O w.u w.h := (fun bad => d279 w x7 bad x28 x5 x8 x19)
  let x31 : wall w.O w.u w.W w.h := Classical.byContradiction (fun bad => d141 w bad x10 x21 x2 x17 x29 x14 x3)
  d124 w x31 x30

lemma d514 (w : Witness) : ¬ pos w.T w.h w.W → ¬ pos w.u w.h w.W → ¬ block w.U w.W w.h w.O w.u → ¬ pos w.T w.W w.E → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.O w.W w.u → ¬ block w.U w.u w.e w.W w.h → ¬ pos w.T w.W w.u → pos w.T w.W w.e → ¬ pos w.T w.W w.U → pos w.O w.T w.W → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =>
  let x12 : ¬ wall w.h w.W w.O w.u := (fun bad => d130 w bad x1)
  let x13 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d154 w bad x5)
  let x14 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x8 bad)
  let x15 : ¬ pos w.O w.W w.T := (fun bad => d1 w x10 bad)
  let x16 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x11)
  let x17 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x16)
  let x18 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x17 bad)
  let x19 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x18 x9 bad x15)
  let x20 : ¬ pos w.T w.W w.h := (fun bad => d513 w bad x0 x12 x2 x3 x5 x9 x10 x16)
  let x21 : block w.O w.u w.e w.W w.h := Classical.byContradiction (fun bad => d512 w x20 bad x0 x4 x13 x6 x7 x8 x9 x10 x16)
  let x22 : pos w.u w.h w.e := Classical.byContradiction (fun bad => d444 w x21 x1 bad x14 x11)
  let x23 : pos w.T w.u w.h := Classical.byContradiction (fun bad => d78 w bad x22)
  let x24 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d328 w x10 x23 bad x7 x16 x20)
  let x25 : ¬ pos w.O w.h w.T := (fun bad => d3 w x24 bad)
  let x26 : ¬ meet w.O w.U w.W w.h := (fun bad => d425 w x17 x24 x10 x9 x20 bad)
  let x27 : ¬ pos w.T w.h w.U := (fun bad => d312 w x10 bad x25 x9 x17 x20)
  let x28 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d196 w x26 bad)
  let x29 : pos w.O w.U w.h := Classical.byContradiction (fun bad => d211 w x24 x27 bad x17)
  d194 w x28 x19 x29 x10 x24

lemma d515 (w : Witness) : pos w.T w.h w.W → ¬ pos w.T w.W w.E → pos w.O w.E w.W → ¬ pos w.T w.E w.W → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x6 : ¬ pos w.E w.h w.W := (fun bad => d200 w x5 x0 bad)
  let x7 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d376 w x2 x0 bad x3 x4 x6)
  let x8 : pos w.O w.h w.W := Classical.byContradiction (fun bad => d375 w x2 x0 bad x1 x4 x6)
  d12 w x7 x8

lemma d516 (w : Witness) : ¬ pos w.O w.T w.H → ¬ pos w.T w.W w.U → pos w.O w.T w.W → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.U w.E w.W := (fun bad => d37 w x1 bad)
  let x6 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x5)
  let x7 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d119 w bad x6)
  let x8 : ¬ pos w.O w.W w.T := (fun bad => d1 w x2 bad)
  let x9 : ¬ pos w.O w.u w.e := (fun bad => d55 w x3 bad)
  let x10 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x9)
  let x11 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x10)
  let x12 : ¬ pos w.O w.W w.U := (fun bad => d205 w bad x1 x8 x11)
  let x13 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x12)
  let x14 : ¬ wall w.U w.E w.W w.H := (fun bad => d103 w bad x5)
  let x15 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x11 bad)
  let x16 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d206 w x15 x1 bad x8)
  let x17 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d120 w bad x1)
  let x18 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x1)
  let x19 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d502 w bad x8 x9)
  let x20 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x8)
  let x21 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d506 w bad x3)
  let x22 : ¬ pos w.e w.W w.H := (fun bad => d182 w x4 x21 bad)
  let x23 : ¬ pos w.T w.H w.W := (fun bad => d19 w x21 bad)
  let x24 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x15 bad)
  let x25 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x9)
  let x26 : ¬ pos w.O w.E w.T := (fun bad => d86 w bad x3)
  let x27 : ¬ pos w.T w.U w.H := (fun bad => d307 w x2 bad x0 x1 x11 x23)
  let x28 : ¬ pos w.U w.H w.E := (fun bad => d45 w x27 bad)
  let x29 : ¬ pos w.U w.H w.W := (fun bad => d246 w bad x23 x27 x1)
  let x30 : ¬ wall w.E w.U w.W w.H := (fun bad => d106 w bad x28)
  let x31 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x29)
  let x32 : ¬ wall w.H w.W w.U w.E := (fun bad => d109 w bad x29)
  let x33 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d507 w bad x0 x2 x3)
  let x34 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x33)
  let x35 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x33 bad)
  let x36 : ¬ pos w.T w.H w.e := (fun bad => d181 w x4 x33 bad)
  let x37 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d402 w x24 x33 x3 bad x8)
  let x38 : ¬ pos w.u w.H w.e := (fun bad => d75 w x36 bad)
  let x39 : ¬ pos w.T w.W w.u := (fun bad => d17 w x37 bad)
  let x40 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d288 w x15 x37 x10 x1 x8 bad)
  let x41 : ¬ pos w.T w.u w.H := (fun bad => d72 w bad x38)
  let x42 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d393 w x21 x35 x39 x22 x34 bad)
  let x43 : ¬ pos w.T w.u w.U := (fun bad => d13 w x40 bad)
  let x44 : ¬ pos w.u w.H w.W := (fun bad => d252 w bad x23 x41 x39)
  let x45 : ¬ meet w.u w.T w.W w.H := (fun bad => d175 w bad x42 x21)
  let x46 : ¬ pos w.T w.U w.e := (fun bad => d399 w x24 bad x3 x43 x11)
  let x47 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x45)
  let x48 : ¬ pos w.U w.e w.W := (fun bad => d242 w bad x34 x1 x46)
  let x49 : ¬ pos w.O w.W w.H := (fun bad => d173 w x47 bad x42)
  let x50 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d164 w bad x48)
  let x51 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x49)
  let x52 : wall w.O w.U w.W w.H := Classical.byContradiction (fun bad => d102 w bad x13 x51 x31 x20 x18)
  let x53 : pos w.O w.U w.H := Classical.byContradiction (fun bad => d91 w x52 bad)
  let x54 : ¬ pos w.O w.H w.U := (fun bad => d5 w x53 bad)
  let x55 : ¬ pos w.O w.E w.H := (fun bad => d271 w x15 bad x26 x54 x0 x25)
  let x56 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d113 w bad x55)
  let x57 : wall w.W w.H w.U w.E := Classical.byContradiction (fun bad => d122 w x14 x30 bad x32 x56 x19 x7 x17)
  let x58 : pos w.E w.W w.H := Classical.byContradiction (fun bad => d108 w x57 bad)
  let x59 : pos w.O w.E w.W := Classical.byContradiction (fun bad => d382 w x16 x58 bad x29 x49 x5)
  let x60 : ¬ pos w.O w.W w.u := (fun bad => d509 w bad x49 x47 x44)
  let x61 : ¬ pos w.T w.U w.W := (fun bad => d511 w bad x60 x50 x43 x39 x33 x1 x2 x9)
  let x62 : ¬ pos w.U w.W w.E := (fun bad => d39 w x61 bad)
  let x63 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d446 w bad x61 x33)
  let x64 : ¬ pos w.U w.W w.u := (fun bad => d238 w bad x39 x61 x43)
  let x65 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x62)
  let x66 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d139 w bad x64)
  let x67 : ¬ pos w.T w.h w.W := (fun bad => d515 w bad x65 x59 x6 x8)
  let x68 : pos w.u w.h w.W := Classical.byContradiction (fun bad => d514 w x67 bad x66 x65 x63 x60 x50 x39 x33 x1 x2 x9)
  let x69 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d372 w x2 x68 x60 x67 bad x39)
  let x70 : pos w.T w.u w.h := Classical.byContradiction (fun bad => d256 w x68 x67 bad x39)
  let x71 : ¬ pos w.T w.W w.h := (fun bad => d465 w bad x69 x1 x67)
  let x72 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d328 w x2 x70 bad x39 x10 x71)
  let x73 : ¬ pos w.O w.h w.T := (fun bad => d3 w x72 bad)
  let x74 : ¬ meet w.O w.U w.W w.h := (fun bad => d425 w x11 x72 x2 x1 x71 bad)
  let x75 : ¬ pos w.T w.h w.U := (fun bad => d312 w x2 bad x73 x1 x11 x71)
  let x76 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d196 w x74 bad)
  let x77 : pos w.O w.U w.h := Classical.byContradiction (fun bad => d211 w x72 x75 bad x11)
  d194 w x76 x16 x77 x2 x72

lemma d517 (w : Witness) : pos w.T w.W w.e → pos w.O w.T w.H → ¬ pos w.O w.W w.T → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.T w.H w.e := (fun bad => d181 w x4 x0 bad)
  d433 w x0 x5 x1 x3 x2

lemma d518 (w : Witness) : pos w.O w.T w.H → pos w.O w.T w.W → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x4 : ¬ pos w.O w.W w.T := (fun bad => d1 w x1 bad)
  let x5 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d506 w bad x2)
  let x6 : ¬ pos w.e w.W w.H := (fun bad => d182 w x3 x5 bad)
  let x7 : ¬ pos w.T w.H w.W := (fun bad => d19 w x5 bad)
  let x8 : ¬ pos w.O w.H w.T := (fun bad => d2 w x0 bad)
  let x9 : ¬ pos w.T w.W w.e := (fun bad => d517 w bad x0 x4 x2)
  let x10 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d264 w x5 x6 bad x9)
  let x11 : ¬ pos w.T w.e w.W := (fun bad => d180 w x3 bad x10)
  d336 w x1 x10 x8 x11 x2 x7

lemma d519 (w : Witness) : ¬ pos w.T w.h w.W → ¬ block w.O w.W w.h w.u w.e → pos w.T w.u w.W → pos w.T w.W w.U → pos w.T w.W w.e → pos w.O w.T w.W → ¬ pos w.O w.u w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x8 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x3 bad)
  let x9 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x8)
  let x10 : ¬ pos w.T w.W w.h := (fun bad => d447 w bad x9)
  let x11 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x3)
  let x12 : ¬ pos w.T w.E w.h := (fun bad => d197 w x7 x9 bad)
  let x13 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x9 x10 x11 x12)
  let x14 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x3 bad x10 x13)
  let x15 : ¬ pos w.U w.W w.h := (fun bad => d26 w bad x14)
  let x16 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d446 w bad x11 x4)
  let x17 : ¬ pos w.T w.W w.u := (fun bad => d17 w x2 bad)
  let x18 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x4 bad)
  let x19 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x4)
  let x20 : ¬ pos w.O w.W w.T := (fun bad => d1 w x5 bad)
  let x21 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x6)
  let x22 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x21)
  let x23 : ¬ pos w.O w.T w.h := (fun bad => d316 w bad x3 x22 x0 x20 x13)
  let x24 : ¬ pos w.T w.u w.h := (fun bad => d328 w x5 bad x23 x17 x21 x10)
  let x25 : ¬ pos w.u w.h w.e := (fun bad => d78 w x24 bad)
  let x26 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x0 x24 x17)
  let x27 : ¬ pos w.T w.h w.e := (fun bad => d410 w x2 bad x24 x19 x0)
  let x28 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d444 w bad x26 x25 x18 x6)
  let x29 : pos w.e w.h w.W := Classical.byContradiction (fun bad => d266 w x4 bad x10 x27)
  let x30 : block w.U w.u w.e w.W w.h := Classical.byContradiction (fun bad => d438 w x24 bad x1 x10 x28 x0 x16 x4)
  d445 w x30 x15 x29 x26 x25

lemma d520 (w : Witness) : pos w.O w.T w.W → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d506 w bad x1)
  let x5 : ¬ pos w.e w.W w.H := (fun bad => d182 w x2 x4 bad)
  let x6 : ¬ pos w.T w.H w.W := (fun bad => d19 w x4 bad)
  let x7 : ¬ pos w.O w.u w.e := (fun bad => d55 w x1 bad)
  let x8 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x7)
  let x9 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x8)
  let x10 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x9 bad)
  let x11 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x10 bad)
  let x12 : ¬ pos w.O w.W w.T := (fun bad => d1 w x0 bad)
  let x13 : ¬ pos w.O w.T w.H := (fun bad => d518 w bad x0 x1)
  let x14 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d507 w bad x13 x0 x1)
  let x15 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d516 w x13 bad x0 x1)
  let x16 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x14)
  let x17 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x14 bad)
  let x18 : ¬ pos w.T w.H w.e := (fun bad => d181 w x2 x14 bad)
  let x19 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d402 w x11 x14 x1 bad x12)
  let x20 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x15)
  let x21 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x15 bad)
  let x22 : ¬ pos w.u w.H w.e := (fun bad => d75 w x18 bad)
  let x23 : ¬ pos w.T w.W w.u := (fun bad => d17 w x19 bad)
  let x24 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x21)
  let x25 : ¬ pos w.T w.u w.H := (fun bad => d72 w bad x22)
  let x26 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d393 w x4 x17 x23 x5 x16 bad)
  let x27 : ¬ pos w.T w.E w.h := (fun bad => d197 w x3 x24 bad)
  let x28 : ¬ pos w.T w.W w.h := (fun bad => d447 w bad x24)
  let x29 : ¬ pos w.u w.H w.W := (fun bad => d252 w bad x6 x25 x23)
  let x30 : ¬ meet w.u w.T w.W w.H := (fun bad => d175 w bad x26 x4)
  let x31 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x24 x28 x20 x27)
  let x32 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x30)
  let x33 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x15 bad x28 x31)
  let x34 : ¬ pos w.O w.W w.H := (fun bad => d173 w x32 bad x26)
  let x35 : ¬ pos w.O w.W w.u := (fun bad => d509 w bad x34 x32 x29)
  let x36 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d154 w bad x35)
  let x37 : pos w.T w.h w.W := Classical.byContradiction (fun bad => d519 w bad x36 x19 x15 x14 x0 x7)
  let x38 : ¬ meet w.U w.T w.W w.h := (fun bad => d193 w bad x33 x37)
  let x39 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x38)
  let x40 : ¬ pos w.O w.h w.W := (fun bad => d190 w x39 bad x33)
  let x41 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d234 w x0 x28 x40 bad)
  let x42 : ¬ pos w.O w.h w.T := (fun bad => d3 w x41 bad)
  let x43 : pos w.O w.U w.h := Classical.byContradiction (fun bad => d211 w x41 x31 bad x9)
  let x44 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d273 w x0 x43 x42 bad x9 x40)
  d187 w x39 x44 x43

lemma d521 (w : Witness) : pos w.T w.h w.W → pos w.T w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : ¬ pos w.O w.u w.e := (fun bad => d55 w x2 bad)
  let x6 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x5)
  let x7 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x6)
  let x8 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x7 bad)
  let x9 : ¬ pos w.O w.T w.W := (fun bad => d520 w bad x2)
  let x10 : ¬ pos w.T w.W w.h := (fun bad => d481 w bad x9 x8)
  let x11 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d506 w bad x2)
  let x12 : ¬ pos w.T w.H w.W := (fun bad => d19 w x11 bad)
  let x13 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x1)
  let x14 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x8 bad)
  let x15 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d404 w x14 x1 x2 bad x9)
  let x16 : ¬ pos w.T w.W w.u := (fun bad => d17 w x15 bad)
  let x17 : ¬ pos w.e w.W w.H := (fun bad => d182 w x3 x11 bad)
  let x18 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x1 bad)
  let x19 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d393 w x11 x18 x16 x17 x13 bad)
  let x20 : ¬ meet w.u w.T w.W w.H := (fun bad => d175 w bad x19 x11)
  let x21 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x20)
  let x22 : ¬ pos w.O w.W w.H := (fun bad => d173 w x21 bad x19)
  let x23 : ¬ pos w.T w.H w.e := (fun bad => d181 w x3 x1 bad)
  let x24 : ¬ pos w.u w.H w.e := (fun bad => d75 w x23 bad)
  let x25 : ¬ pos w.T w.u w.H := (fun bad => d72 w bad x24)
  let x26 : ¬ pos w.u w.H w.W := (fun bad => d252 w bad x12 x25 x16)
  let x27 : ¬ pos w.O w.W w.u := (fun bad => d509 w bad x22 x21 x26)
  let x28 : ¬ pos w.O w.W w.T := (fun bad => d368 w bad x19 x27 x12 x22 x16)
  let x29 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d489 w x28 x12 x13 bad x9 x2)
  let x30 : ¬ pos w.T w.U w.W := (fun bad => d475 w bad x9 x13 x28 x2)
  let x31 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x29 bad)
  let x32 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x31)
  let x33 : ¬ pos w.T w.E w.h := (fun bad => d197 w x4 x32 bad)
  let x34 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x32 x10 x30 x33)
  let x35 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x29 bad x10 x34)
  let x36 : ¬ pos w.U w.W w.E := (fun bad => d39 w x30 bad)
  let x37 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x36)
  let x38 : ¬ pos w.O w.H w.W := (fun bad => d371 w bad x15 x9 x26 x27 x12)
  let x39 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x38)
  let x40 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x28)
  let x41 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x22)
  let x42 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x9)
  let x43 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x8 bad)
  let x44 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x43 bad)
  let x45 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x44)
  let x46 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x45)
  let x47 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x5)
  let x48 : ¬ pos w.E w.h w.W := (fun bad => d200 w x4 x0 bad)
  let x49 : ¬ pos w.O w.U w.W := (fun bad => d455 w x0 bad x35 x37 x34 x33 x9 x7)
  let x50 : ¬ meet w.U w.T w.W w.h := (fun bad => d193 w bad x35 x0)
  let x51 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x49)
  let x52 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x50)
  let x53 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x51 bad x41 x39 x40 x42)
  let x54 : ¬ pos w.O w.h w.W := (fun bad => d190 w x52 bad x35)
  let x55 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d92 w x53 bad)
  let x56 : ¬ pos w.O w.E w.W := (fun bad => d375 w bad x0 x54 x37 x28 x48)
  d269 w x46 x55 x28 x47 x7 x56

lemma d522 (w : Witness) : ¬ pos w.T w.u w.h → ¬ pos w.u w.h w.W → block w.U w.u w.e w.W w.h → ¬ pos w.T w.h w.W → ¬ pos w.U w.W w.h → pos w.T w.u w.W → pos w.T w.W w.e → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x6)
  let x9 : ¬ pos w.u w.h w.e := (fun bad => d78 w x0 bad)
  let x10 : ¬ pos w.T w.h w.e := (fun bad => d410 w x5 bad x0 x8 x3)
  let x11 : ¬ pos w.e w.h w.W := (fun bad => d445 w x2 x4 bad x1 x9)
  d266 w x6 x11 x7 x10

lemma d523 (w : Witness) : wall w.W w.H w.U w.E → ¬ pos w.O w.W w.E → pos w.O w.W w.U → ¬ pos w.U w.W w.E → ¬ pos w.O w.W w.H → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.U w.W w.H := Classical.byContradiction (fun bad => d107 w x0 bad)
  let x6 : pos w.E w.W w.H := Classical.byContradiction (fun bad => d108 w x0 bad)
  let x7 : ¬ pos w.U w.H w.W := (fun bad => d25 w x5 bad)
  d384 w x2 x6 x1 x7 x4 x3

lemma d524 (w : Witness) : ¬ pos w.T w.u w.h → block w.U w.u w.e w.W w.h → ¬ pos w.T w.h w.W → ¬ pos w.U w.W w.h → pos w.T w.u w.W → pos w.T w.W w.e → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : ¬ pos w.T w.W w.u := (fun bad => d17 w x4 bad)
  let x8 : ¬ pos w.u w.h w.W := (fun bad => d256 w bad x2 x0 x7)
  d522 w x0 x8 x1 x2 x3 x4 x5 x6

lemma d525 (w : Witness) : ¬ pos w.T w.H w.U → ¬ pos w.O w.U w.W → pos w.T w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x2)
  let x6 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d506 w bad x3)
  let x7 : ¬ pos w.e w.W w.H := (fun bad => d182 w x4 x6 bad)
  let x8 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x2 bad)
  let x9 : ¬ pos w.O w.T w.W := (fun bad => d520 w bad x3)
  let x10 : ¬ pos w.O w.u w.e := (fun bad => d55 w x3 bad)
  let x11 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x10)
  let x12 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x11)
  let x13 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x12 bad)
  let x14 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x13 bad)
  let x15 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d404 w x14 x2 x3 bad x9)
  let x16 : ¬ pos w.T w.W w.u := (fun bad => d17 w x15 bad)
  let x17 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d393 w x6 x8 x16 x7 x5 bad)
  let x18 : ¬ meet w.u w.T w.W w.H := (fun bad => d175 w bad x17 x6)
  let x19 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x18)
  let x20 : ¬ pos w.O w.W w.H := (fun bad => d173 w x19 bad x17)
  let x21 : ¬ pos w.T w.H w.W := (fun bad => d19 w x6 bad)
  let x22 : ¬ pos w.T w.H w.e := (fun bad => d181 w x4 x2 bad)
  let x23 : ¬ pos w.u w.H w.e := (fun bad => d75 w x22 bad)
  let x24 : ¬ pos w.T w.u w.H := (fun bad => d72 w bad x23)
  let x25 : ¬ pos w.u w.H w.W := (fun bad => d252 w bad x21 x24 x16)
  let x26 : ¬ pos w.O w.W w.u := (fun bad => d509 w bad x20 x19 x25)
  let x27 : ¬ pos w.O w.W w.T := (fun bad => d368 w bad x17 x26 x21 x20 x16)
  let x28 : ¬ pos w.T w.U w.W := (fun bad => d475 w bad x9 x5 x27 x3)
  let x29 : ¬ pos w.U w.W w.E := (fun bad => d39 w x28 bad)
  let x30 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x9)
  let x31 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x27)
  let x32 : ¬ pos w.O w.H w.W := (fun bad => d371 w bad x15 x9 x25 x26 x21)
  let x33 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x32)
  let x34 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x20)
  let x35 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x1)
  let x36 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x35 bad x34 x33 x31 x30)
  let x37 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d92 w x36 bad)
  let x38 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x10)
  let x39 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x13 bad)
  let x40 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x39 bad)
  let x41 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x40)
  let x42 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x41)
  let x43 : pos w.O w.E w.W := Classical.byContradiction (fun bad => d269 w x42 x37 x27 x38 x12 bad)
  let x44 : ¬ pos w.O w.W w.E := (fun bad => d8 w x43 bad)
  let x45 : ¬ wall w.W w.H w.U w.E := (fun bad => d523 w bad x44 x37 x29 x20)
  let x46 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x1)
  let x47 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x29)
  let x48 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d121 w bad x47)
  let x49 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x29)
  let x50 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d118 w bad x28)
  let x51 : ¬ pos w.O w.T w.H := (fun bad => d517 w x2 bad x27 x3)
  let x52 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d502 w bad x27 x10)
  let x53 : ¬ pos w.O w.E w.T := (fun bad => d86 w bad x3)
  let x54 : ¬ pos w.U w.E w.H := (fun bad => d44 w x0 bad)
  let x55 : ¬ pos w.T w.E w.H := (fun bad => d401 w x13 bad x53 x0 x51)
  let x56 : ¬ wall w.U w.E w.W w.H := (fun bad => d104 w bad x54)
  let x57 : ¬ pos w.E w.H w.W := (fun bad => d258 w bad x21 x55 x47)
  let x58 : wall w.H w.W w.U w.E := Classical.byContradiction (fun bad => d122 w x56 x49 x45 bad x46 x52 x50 x48)
  d110 w x58 x57

lemma d526 (w : Witness) : ¬ pos w.T w.u w.h → ¬ pos w.T w.h w.W → ¬ pos w.U w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ block w.O w.u w.e w.W w.h → ¬ block w.O w.W w.h w.u w.e → pos w.T w.u w.W → pos w.T w.W w.e → ¬ pos w.T w.W w.h → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : block w.U w.u w.e w.W w.h := Classical.byContradiction (fun bad => d438 w x0 bad x5 x8 x4 x1 x3 x7)
  d524 w x0 x9 x1 x2 x6 x7 x8

lemma d527 (w : Witness) : pos w.T w.W w.e → ¬ pos w.O w.T w.e → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : ¬ pos w.O w.u w.e := (fun bad => d55 w x1 bad)
  let x5 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x4)
  let x6 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x5)
  let x7 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x6 bad)
  let x8 : ¬ pos w.O w.T w.W := (fun bad => d520 w bad x1)
  let x9 : ¬ pos w.T w.W w.h := (fun bad => d481 w bad x8 x7)
  let x10 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d506 w bad x1)
  let x11 : ¬ pos w.e w.W w.H := (fun bad => d182 w x2 x10 bad)
  let x12 : ¬ pos w.T w.H w.W := (fun bad => d19 w x10 bad)
  let x13 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x7 bad)
  let x14 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x13 bad)
  let x15 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x14)
  let x16 : pos w.O w.T w.E := Classical.byContradiction (fun bad => d85 w bad x15)
  let x17 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x7 bad)
  let x18 : ¬ pos w.O w.E w.U := (fun bad => d89 w bad x4)
  let x19 : ¬ pos w.O w.E w.T := (fun bad => d86 w bad x1)
  let x20 : ¬ pos w.T w.e w.W := (fun bad => d18 w bad x0)
  let x21 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d68 w x0 bad)
  let x22 : ¬ pos w.T w.H w.e := (fun bad => d181 w x2 x0 bad)
  let x23 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d404 w x17 x0 x1 bad x8)
  let x24 : ¬ pos w.u w.H w.e := (fun bad => d75 w x22 bad)
  let x25 : ¬ pos w.T w.W w.u := (fun bad => d17 w x23 bad)
  let x26 : ¬ pos w.T w.u w.H := (fun bad => d72 w bad x24)
  let x27 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d393 w x10 x21 x25 x11 x20 bad)
  let x28 : ¬ pos w.u w.H w.W := (fun bad => d252 w bad x12 x26 x25)
  let x29 : ¬ meet w.u w.T w.W w.H := (fun bad => d175 w bad x27 x10)
  let x30 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x29)
  let x31 : ¬ pos w.O w.W w.H := (fun bad => d173 w x30 bad x27)
  let x32 : ¬ pos w.O w.W w.u := (fun bad => d509 w bad x31 x30 x28)
  let x33 : ¬ pos w.O w.u w.W := (fun bad => d369 w bad x10 x31 x25 x8 x28)
  let x34 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d154 w bad x32)
  let x35 : ¬ pos w.O w.W w.T := (fun bad => d368 w bad x27 x32 x12 x31 x25)
  let x36 : ¬ pos w.O w.H w.W := (fun bad => d371 w bad x23 x8 x28 x32 x12)
  let x37 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x33)
  let x38 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d502 w bad x35 x4)
  let x39 : ¬ pos w.O w.T w.H := (fun bad => d517 w x0 bad x35 x1)
  let x40 : ¬ pos w.T w.U w.W := (fun bad => d475 w bad x8 x20 x35 x1)
  let x41 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d489 w x35 x12 x20 bad x8 x1)
  let x42 : ¬ pos w.U w.W w.E := (fun bad => d39 w x40 bad)
  let x43 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d118 w bad x40)
  let x44 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d446 w bad x40 x0)
  let x45 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x41 bad)
  let x46 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x42)
  let x47 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x42)
  let x48 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x45)
  let x49 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d121 w bad x46)
  let x50 : ¬ pos w.T w.E w.h := (fun bad => d197 w x3 x48 bad)
  let x51 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x48 x9 x40 x50)
  let x52 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x41 bad x9 x51)
  let x53 : ¬ pos w.U w.W w.h := (fun bad => d26 w bad x52)
  let x54 : ¬ pos w.T w.h w.W := (fun bad => d521 w bad x0 x1)
  let x55 : ¬ pos w.O w.T w.h := (fun bad => d316 w bad x41 x6 x54 x35 x51)
  let x56 : pos w.T w.u w.h := Classical.byContradiction (fun bad => d526 w bad x54 x53 x44 x37 x34 x23 x0 x9)
  let x57 : pos w.T w.u w.U := Classical.byContradiction (fun bad => d300 w x7 x56 x5 x51 x55 bad)
  let x58 : ¬ pos w.T w.U w.u := (fun bad => d13 w bad x57)
  let x59 : ¬ pos w.T w.H w.U := (fun bad => d345 w bad x23 x58 x12 x40 x26)
  let x60 : ¬ pos w.U w.E w.H := (fun bad => d44 w x59 bad)
  let x61 : ¬ pos w.T w.E w.H := (fun bad => d401 w x7 bad x19 x59 x39)
  let x62 : pos w.O w.U w.W := Classical.byContradiction (fun bad => d525 w x59 bad x0 x1)
  let x63 : ¬ wall w.U w.E w.W w.H := (fun bad => d104 w bad x60)
  let x64 : ¬ pos w.O w.E w.H := (fun bad => d222 w bad x61 x39 x19)
  let x65 : ¬ pos w.E w.H w.W := (fun bad => d258 w bad x12 x61 x46)
  let x66 : ¬ pos w.O w.W w.U := (fun bad => d4 w x62 bad)
  let x67 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d268 w x16 x62 x8 x18 x6 bad)
  let x68 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d113 w bad x64)
  let x69 : ¬ wall w.H w.W w.U w.E := (fun bad => d110 w bad x65)
  let x70 : ¬ pos w.U w.W w.H := (fun bad => d387 w x67 bad x36 x42 x66 x65)
  let x71 : wall w.W w.H w.U w.E := Classical.byContradiction (fun bad => d122 w x63 x47 bad x69 x68 x38 x43 x49)
  d107 w x71 x70

lemma d528 (w : Witness) : ¬ pos w.O w.T w.e → False :=
  fun x0 =>
  let x1 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x2 : ¬ pos w.O w.u w.e := (fun bad => d55 w x0 bad)
  let x3 : ¬ pos w.O w.u w.T := (fun bad => d51 w bad x2)
  let x4 : ¬ pos w.O w.T w.U := (fun bad => d81 w bad x3)
  let x5 : pos w.O w.U w.T := Classical.byContradiction (fun bad => d32 w x4 bad)
  let x6 : pos w.O w.U w.E := Classical.byContradiction (fun bad => d35 w x5 bad)
  let x7 : pos w.O w.T w.u := Classical.byContradiction (fun bad => d83 w x5 bad)
  let x8 : pos w.O w.e w.u := Classical.byContradiction (fun bad => d88 w x6 bad)
  let x9 : pos w.O w.e w.T := Classical.byContradiction (fun bad => d57 w bad x8)
  let x10 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d506 w bad x0)
  let x11 : ¬ pos w.T w.H w.W := (fun bad => d19 w x10 bad)
  let x12 : ¬ pos w.e w.W w.H := (fun bad => d182 w x1 x10 bad)
  let x13 : ¬ pos w.O w.T w.W := (fun bad => d520 w bad x0)
  let x14 : ¬ pos w.T w.W w.e := (fun bad => d527 w bad x0)
  let x15 : ¬ pos w.T w.u w.W := (fun bad => d406 w x9 bad x13 x3 x14)
  let x16 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d264 w x10 x12 bad x14)
  let x17 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d216 w x7 x15 bad x13)
  let x18 : pos w.u w.e w.H := Classical.byContradiction (fun bad => d73 w x16 bad)
  let x19 : ¬ pos w.T w.e w.W := (fun bad => d180 w x1 bad x16)
  let x20 : pos w.T w.H w.u := Classical.byContradiction (fun bad => d71 w bad x18)
  let x21 : ¬ pos w.u w.e w.W := (fun bad => d67 w x19 bad)
  let x22 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x21)
  let x23 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d253 w x20 bad x11 x22)
  let x24 : ¬ pos w.u w.H w.W := (fun bad => d28 w x23 bad)
  let x25 : ¬ meet w.u w.T w.W w.H := (fun bad => d175 w bad x23 x10)
  let x26 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x25)
  let x27 : ¬ pos w.O w.W w.H := (fun bad => d173 w x26 bad x23)
  d509 w x17 x27 x26 x24

lemma d529 (w : Witness) : ¬ pos w.O w.u w.e → False :=
  fun x0 =>
  let x1 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  d54 w x1 x0

lemma d530 (w : Witness) : ¬ pos w.O w.E w.T → False :=
  fun x0 =>
  let x1 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  d87 w x0 x1

lemma d531 (w : Witness) : ¬ pos w.O w.u w.T → False :=
  fun x0 =>
  let x1 : pos w.O w.u w.e := Classical.byContradiction (fun bad => d529 w bad)
  d52 w x0 x1

lemma d532 (w : Witness) : pos w.O w.T w.u → False :=
  fun x0 =>
  let x1 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  d0 w x0 x1

lemma d533 (w : Witness) : ¬ pos w.O w.T w.U → False :=
  fun x0 =>
  let x1 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  d82 w x0 x1

lemma d534 (w : Witness) : pos w.O w.e w.u → False :=
  fun x0 =>
  let x1 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  d53 w x1 x0

lemma d535 (w : Witness) : pos w.O w.U w.T → False :=
  fun x0 =>
  let x1 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  d83 w x0 x1

lemma d536 (w : Witness) : pos w.O w.e w.T → False :=
  fun x0 =>
  let x1 : ¬ pos w.O w.e w.u := (fun bad => d534 w bad)
  d56 w x0 x1

lemma d537 (w : Witness) : pos w.O w.U w.E → False :=
  fun x0 =>
  let x1 : ¬ pos w.O w.e w.u := (fun bad => d534 w bad)
  d88 w x0 x1

lemma d538 (w : Witness) : pos w.O w.T w.E → False :=
  fun x0 =>
  let x1 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  d84 w x0 x1

lemma d539 (w : Witness) : pos w.T w.U w.u → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x5 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x6 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x7 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x8 : pos w.O w.E w.T := Classical.byContradiction (fun bad => d530 w bad)
  let x9 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x10 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x2 x1 x7)
  let x11 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d208 w x4 x2 bad x1)
  let x12 : ¬ pos w.U w.W w.E := (fun bad => d39 w x2 bad)
  let x13 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x12)
  let x14 : ¬ pos w.T w.u w.U := (fun bad => d13 w x0 bad)
  let x15 : ¬ pos w.O w.W w.T := (fun bad => d295 w bad x0 x7 x3 x5 x2)
  let x16 : ¬ pos w.T w.W w.U := (fun bad => d293 w x6 bad x1 x14 x7 x3)
  let x17 : pos w.O w.E w.W := Classical.byContradiction (fun bad => d220 w x8 x13 bad x15)
  let x18 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x13 x15 x9)
  let x19 : ¬ pos w.U w.E w.W := (fun bad => d37 w x16 bad)
  let x20 : wall w.W w.H w.U w.E := Classical.byContradiction (fun bad => d429 w x11 bad x18 x12 x16)
  let x21 : pos w.U w.W w.H := Classical.byContradiction (fun bad => d107 w x20 bad)
  let x22 : pos w.E w.W w.H := Classical.byContradiction (fun bad => d108 w x20 bad)
  let x23 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d523 w x20 x18 x11 x12 bad)
  let x24 : ¬ pos w.E w.H w.W := (fun bad => d30 w x22 bad)
  let x25 : ¬ pos w.O w.H w.W := (fun bad => d11 w x23 bad)
  d386 w x17 x21 x25 x19 x10 x24

lemma d540 (w : Witness) : ¬ pos w.O w.H w.W → wall w.W w.H w.U w.E → ¬ pos w.U w.E w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : pos w.O w.E w.T := Classical.byContradiction (fun bad => d530 w bad)
  let x8 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x9 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x10 : pos w.E w.W w.H := Classical.byContradiction (fun bad => d108 w x1 bad)
  let x11 : ¬ pos w.E w.H w.W := (fun bad => d30 w x10 bad)
  let x12 : pos w.U w.W w.H := Classical.byContradiction (fun bad => d107 w x1 bad)
  let x13 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x4 x3 x6)
  let x14 : ¬ pos w.U w.W w.E := (fun bad => d39 w x4 bad)
  let x15 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x14)
  let x16 : ¬ pos w.O w.E w.W := (fun bad => d386 w bad x12 x0 x2 x13 x11)
  let x17 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d220 w x7 x15 x16 bad)
  let x18 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d365 w x17 x12 x13 bad x0 x4)
  let x19 : ¬ pos w.e w.W w.H := (fun bad => d182 w x8 x18 bad)
  let x20 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d264 w x18 x19 bad x5)
  let x21 : ¬ pos w.O w.W w.e := (fun bad => d379 w bad x18 x0 x5 x3 x19)
  let x22 : ¬ pos w.T w.e w.W := (fun bad => d180 w x8 bad x20)
  d225 w x9 x22 x21 x3

lemma d541 (w : Witness) : ¬ pos w.T w.h w.u → ¬ pos w.U w.u w.W → ¬ pos w.O w.h w.T → ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.W → ¬ block w.U w.W w.h w.u w.e → ¬ block w.U w.W w.h w.O w.u → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x10 : ¬ pos w.O w.e w.u := (fun bad => d534 w bad)
  let x11 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x12 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x13 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d162 w bad x1)
  let x14 : ¬ block w.U w.O w.u w.W w.h := (fun bad => d137 w bad x1)
  let x15 : ¬ pos w.O w.h w.W := (fun bad => d231 w bad x4 x2 x7)
  let x16 : ¬ wall w.h w.W w.O w.u := (fun bad => d129 w bad x15)
  let x17 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d133 w bad x7)
  let x18 : ¬ pos w.u w.W w.e := (fun bad => d69 w x8 bad)
  let x19 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x18)
  let x20 : ¬ block w.T w.O w.u w.W w.h := (fun bad => d132 w bad x19)
  let x21 : ¬ pos w.u w.W w.h := (fun bad => d255 w bad x3 x0 x19)
  let x22 : ¬ pos w.O w.h w.u := (fun bad => d218 w bad x0 x2 x9)
  let x23 : ¬ wall w.W w.h w.O w.u := (fun bad => d128 w bad x21)
  let x24 : ¬ wall w.u w.O w.W w.h := (fun bad => d126 w bad x22)
  let x25 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d156 w bad x22)
  let x26 : wall w.O w.u w.W w.h := Classical.byContradiction (fun bad => d141 w bad x24 x23 x16 x20 x17 x14 x6)
  let x27 : block w.O w.u w.e w.W w.h := Classical.byContradiction (fun bad => d483 w x0 x4 x13 x5 x3 bad x25 x8)
  let x28 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d123 w x26 bad)
  let x29 : pos w.O w.e w.W := Classical.byContradiction (fun bad => d152 w x27 bad)
  let x30 : ¬ pos w.O w.W w.u := (fun bad => d7 w x28 bad)
  d275 w x12 x29 x11 x30 x7 x10

lemma d542 (w : Witness) : ¬ pos w.T w.W w.U → ¬ pos w.O w.h w.T → ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x8 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x9 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x10 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x11 : ¬ pos w.u w.W w.e := (fun bad => d69 w x6 bad)
  let x12 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x11)
  let x13 : ¬ pos w.T w.U w.u := (fun bad => d539 w bad x4 x5 x12)
  let x14 : ¬ pos w.U w.u w.e := (fun bad => d58 w x13 bad)
  let x15 : ¬ pos w.T w.e w.U := (fun bad => d60 w bad x14)
  let x16 : ¬ pos w.U w.W w.e := (fun bad => d243 w bad x6 x5 x15)
  let x17 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d167 w bad x16)
  let x18 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x5 x4 x8)
  let x19 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d138 w bad x18)
  let x20 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d208 w x7 x5 bad x4)
  let x21 : ¬ pos w.U w.W w.E := (fun bad => d39 w x5 bad)
  let x22 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x21)
  let x23 : ¬ pos w.U w.E w.W := (fun bad => d37 w x0 bad)
  let x24 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x12 x0 x13)
  let x25 : pos w.T w.h w.u := Classical.byContradiction (fun bad => d541 w bad x24 x1 x2 x3 x17 x19 x4 x6)
  let x26 : ¬ pos w.O w.W w.T := (fun bad => d327 w bad x25 x1 x12 x9 x3)
  let x27 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x22 x26 x10)
  let x28 : wall w.W w.H w.U w.E := Classical.byContradiction (fun bad => d429 w x20 bad x27 x21 x0)
  let x29 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d523 w x28 x27 x20 x21 bad)
  let x30 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d540 w bad x28 x23 x4 x5 x6)
  d11 w x29 x30

lemma d543 (w : Witness) : ¬ pos w.O w.H w.W → pos w.U w.W w.H → pos w.O w.W w.T → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x9 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x4 x3 x6)
  let x10 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d365 w x2 x1 x9 bad x0 x4)
  let x11 : ¬ pos w.e w.W w.H := (fun bad => d182 w x7 x10 bad)
  let x12 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d264 w x10 x11 bad x5)
  let x13 : ¬ pos w.O w.W w.e := (fun bad => d379 w bad x10 x0 x5 x3 x11)
  let x14 : ¬ pos w.T w.e w.W := (fun bad => d180 w x7 bad x12)
  d225 w x8 x14 x13 x3

lemma d544 (w : Witness) : ¬ pos w.T w.e w.W → pos w.O w.H w.W → pos w.O w.W w.T → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x6 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x7 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x8 : pos w.O w.W w.e := Classical.byContradiction (fun bad => d225 w x5 x0 bad x3)
  let x9 : ¬ pos w.T w.H w.W := (fun bad => d472 w x8 x0 bad x3 x4)
  let x10 : pos w.O w.H w.T := Classical.byContradiction (fun bad => d228 w x1 x9 bad x3)
  let x11 : ¬ pos w.O w.T w.H := (fun bad => d2 w bad x10)
  let x12 : ¬ pos w.O w.H w.e := (fun bad => d185 w x6 x2 x8 x10 bad)
  let x13 : ¬ pos w.T w.e w.H := (fun bad => d335 w x2 bad x11 x0 x7 x9)
  d227 w x10 x13 x12 x7

lemma d545 (w : Witness) : pos w.O w.H w.T → pos w.O w.W w.e → ¬ pos w.T w.e w.H → pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x6 : ¬ pos w.O w.H w.e := (fun bad => d185 w x4 x3 x1 x0 bad)
  d227 w x0 x2 x6 x5

lemma d546 (w : Witness) : pos w.T w.H w.W → ¬ pos w.T w.H w.u → pos w.T w.W w.u → pos w.O w.H w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ pos w.T w.W w.H := (fun bad => d19 w bad x0)
  let x5 : ¬ pos w.u w.H w.W := (fun bad => d503 w bad x0 x3)
  d251 w x2 x5 x4 x1

lemma d547 (w : Witness) : pos w.O w.H w.W → pos w.O w.W w.T → ¬ pos w.T w.W w.e → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x6 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d544 w bad x0 x1 x3 x2)
  let x7 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x6 bad)
  let x8 : ¬ pos w.T w.e w.H := (fun bad => d180 w x4 x6 bad)
  let x9 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d63 w bad x7)
  let x10 : ¬ pos w.u w.e w.H := (fun bad => d74 w x8 bad)
  let x11 : ¬ pos w.T w.H w.u := (fun bad => d70 w bad x10)
  let x12 : ¬ pos w.T w.H w.W := (fun bad => d546 w bad x11 x9 x0)
  let x13 : pos w.O w.H w.T := Classical.byContradiction (fun bad => d228 w x0 x12 bad x3)
  let x14 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d340 w x13 x6 x5 bad x3 x8)
  let x15 : ¬ pos w.e w.W w.H := (fun bad => d182 w x4 x14 bad)
  d264 w x14 x15 x8 x2

lemma d548 (w : Witness) : pos w.T w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x6 : ¬ pos w.e w.W w.H := (fun bad => d182 w x4 x0 bad)
  let x7 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d264 w x0 x6 bad x3)
  let x8 : ¬ pos w.O w.W w.e := (fun bad => d379 w bad x0 x1 x3 x2 x6)
  let x9 : ¬ pos w.T w.e w.W := (fun bad => d180 w x4 bad x7)
  d225 w x5 x9 x8 x2

lemma d549 (w : Witness) : ¬ pos w.O w.H w.T → ¬ wall w.H w.W w.U w.E → ¬ pos w.T w.W w.H → ¬ pos w.O w.U w.H → ¬ wall w.W w.H w.U w.E → pos w.O w.W w.T → ¬ block w.O w.U w.E w.W w.H → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ pos w.O w.U w.E := (fun bad => d537 w bad)
  let x9 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x10 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x11 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x12 : ¬ pos w.U w.W w.E := (fun bad => d39 w x7 bad)
  let x13 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x12)
  let x14 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d121 w bad x13)
  let x15 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x12)
  let x16 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d118 w bad x7)
  let x17 : ¬ pos w.O w.H w.E := (fun bad => d270 w x10 bad x9 x3 x0 x8)
  let x18 : ¬ pos w.T w.H w.U := (fun bad => d306 w x5 bad x0 x7 x11 x2)
  let x19 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d117 w bad x17)
  let x20 : ¬ pos w.U w.E w.H := (fun bad => d44 w x18 bad)
  let x21 : wall w.U w.E w.W w.H := Classical.byContradiction (fun bad => d122 w bad x15 x4 x1 x6 x19 x16 x14)
  d104 w x21 x20

lemma d550 (w : Witness) : pos w.T w.e w.H → ¬ pos w.O w.T w.H → ¬ pos w.T w.H w.W → pos w.O w.W w.T → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x6 : ¬ pos w.T w.e w.W := (fun bad => d180 w x4 bad x0)
  d335 w x3 x0 x1 x6 x5 x2

lemma d551 (w : Witness) : ¬ pos w.T w.H w.W → ¬ pos w.T w.W w.H → ¬ pos w.O w.U w.H → ¬ pos w.U w.W w.H → pos w.O w.W w.T → pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x9 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x10 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x11 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x3)
  let x12 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x7 x6 x8)
  let x13 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x12)
  let x14 : ¬ pos w.U w.W w.E := (fun bad => d39 w x7 bad)
  let x15 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x14)
  let x16 : ¬ pos w.E w.H w.W := (fun bad => d391 w x5 bad x15 x3 x0 x14)
  let x17 : ¬ wall w.H w.W w.U w.E := (fun bad => d110 w bad x16)
  let x18 : pos w.O w.H w.T := Classical.byContradiction (fun bad => d549 w bad x17 x1 x2 x11 x4 x13 x7)
  let x19 : ¬ pos w.O w.T w.H := (fun bad => d2 w bad x18)
  let x20 : ¬ pos w.T w.e w.H := (fun bad => d550 w bad x19 x0 x4)
  let x21 : ¬ pos w.T w.e w.W := (fun bad => d340 w x18 bad x9 x1 x6 x20)
  let x22 : ¬ pos w.O w.W w.e := (fun bad => d545 w x18 bad x20 x4)
  d225 w x10 x21 x22 x6

lemma d552 (w : Witness) : ¬ pos w.T w.e w.H → pos w.O w.H w.T → ¬ pos w.T w.W w.H → pos w.O w.W w.T → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x6 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x7 : ¬ pos w.T w.e w.W := (fun bad => d340 w x1 bad x5 x2 x4 x0)
  let x8 : ¬ pos w.O w.W w.e := (fun bad => d545 w x1 bad x0 x3)
  d225 w x6 x7 x8 x4

lemma d553 (w : Witness) : ¬ pos w.T w.e w.W → pos w.T w.H w.W → ¬ pos w.O w.H w.W → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x6 : ¬ pos w.e w.H w.W := (fun bad => d183 w x4 x1 bad)
  let x7 : pos w.O w.W w.e := Classical.byContradiction (fun bad => d225 w x5 x0 bad x3)
  d378 w x7 x1 x2 x0 x3 x6

lemma d554 (w : Witness) : ¬ pos w.T w.h w.U → pos w.T w.u w.h → ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x8 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x9 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x10 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x11 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x12 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x13 : ¬ pos w.u w.W w.e := (fun bad => d69 w x6 bad)
  let x14 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x13)
  let x15 : ¬ pos w.T w.U w.u := (fun bad => d539 w bad x4 x5 x14)
  let x16 : ¬ pos w.U w.u w.e := (fun bad => d58 w x15 bad)
  let x17 : ¬ pos w.T w.e w.U := (fun bad => d60 w bad x16)
  let x18 : ¬ pos w.U w.W w.e := (fun bad => d243 w bad x6 x5 x17)
  let x19 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d167 w bad x18)
  let x20 : ¬ pos w.O w.U w.u := (fun bad => d204 w bad x15 x8 x7)
  let x21 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x5 x4 x7)
  let x22 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d138 w bad x21)
  let x23 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x21)
  let x24 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d133 w bad x4)
  let x25 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x4)
  let x26 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x5)
  let x27 : ¬ block w.T w.O w.u w.W w.h := (fun bad => d132 w bad x14)
  let x28 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d301 w x12 x1 x8 x0 bad x15)
  let x29 : ¬ pos w.O w.h w.T := (fun bad => d3 w x28 bad)
  let x30 : ¬ pos w.O w.h w.W := (fun bad => d231 w bad x3 x29 x4)
  let x31 : ¬ wall w.h w.W w.O w.u := (fun bad => d129 w bad x30)
  let x32 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d542 w bad x29 x2 x3 x4 x5 x6)
  let x33 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d291 w x11 x32 bad x15 x7 x14)
  let x34 : ¬ pos w.T w.h w.u := (fun bad => d327 w x33 bad x29 x14 x8 x3)
  let x35 : ¬ pos w.u w.W w.h := (fun bad => d255 w bad x2 x34 x14)
  let x36 : ¬ pos w.O w.h w.u := (fun bad => d218 w bad x34 x29 x8)
  let x37 : ¬ wall w.W w.h w.O w.u := (fun bad => d128 w bad x35)
  let x38 : ¬ wall w.u w.O w.W w.h := (fun bad => d126 w bad x36)
  let x39 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d156 w bad x36)
  let x40 : ¬ pos w.O w.H w.W := (fun bad => d547 w bad x33 x6 x4)
  let x41 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x40)
  let x42 : ¬ pos w.U w.W w.H := (fun bad => d543 w x40 bad x33 x4 x5 x6)
  let x43 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x42)
  let x44 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x23 bad x43 x41 x26 x25)
  let x45 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x44 bad)
  let x46 : ¬ pos w.O w.U w.H := (fun bad => d5 w bad x45)
  let x47 : ¬ pos w.T w.W w.H := (fun bad => d548 w bad x40 x4 x6)
  let x48 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d551 w bad x47 x46 x42 x33 x32 x4 x5)
  let x49 : ¬ pos w.e w.H w.W := (fun bad => d183 w x9 x48 bad)
  let x50 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d553 w bad x48 x40 x4)
  let x51 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x50 bad)
  let x52 : ¬ pos w.T w.e w.H := (fun bad => d180 w x9 x50 bad)
  let x53 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x50 x47 x14 x52)
  let x54 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d392 w x48 x51 x14 x49 x6 bad)
  let x55 : ¬ pos w.O w.H w.T := (fun bad => d340 w bad x50 x10 x47 x4 x52)
  let x56 : ¬ meet w.u w.T w.W w.H := (fun bad => d176 w bad x54 x48)
  let x57 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d217 w x11 x53 bad x55)
  let x58 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x56)
  let x59 : ¬ pos w.O w.u w.W := (fun bad => d171 w x58 bad x57)
  let x60 : ¬ wall w.O w.u w.W w.h := (fun bad => d123 w bad x59)
  let x61 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x59)
  let x62 : block w.U w.O w.u w.W w.h := Classical.byContradiction (fun bad => d141 w x60 x38 x37 x31 x27 x24 bad x22)
  let x63 : block w.U w.u w.e w.W w.h := Classical.byContradiction (fun bad => d483 w x34 x3 bad x19 x2 x61 x39 x6)
  let x64 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d136 w x62 bad)
  let x65 : pos w.U w.u w.h := Classical.byContradiction (fun bad => d163 w x63 bad)
  let x66 : ¬ pos w.O w.U w.h := (fun bad => d6 w bad x64)
  d358 w x12 x65 x20 x0 x66 x15

lemma d555 (w : Witness) : pos w.T w.E w.W → pos w.T w.h w.U → ¬ pos w.T w.h w.W → ¬ pos w.T w.U w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : ¬ pos w.T w.E w.h := (fun bad => d197 w x4 x0 bad)
  d407 w x1 x0 x2 x3 x5

lemma d556 (w : Witness) : pos w.O w.h w.U → pos w.O w.W w.T → pos w.O w.h w.T → pos w.O w.W w.U → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ meet w.O w.U w.W w.h := (fun bad => d188 w bad x3 x0)
  let x5 : ¬ meet w.U w.T w.W w.h := (fun bad => d195 w bad x3 x1 x0 x2)
  d196 w x4 x5

lemma d557 (w : Witness) : ¬ pos w.O w.u w.W → ¬ pos w.O w.h w.U → ¬ pos w.O w.h w.W → pos w.O w.W w.T → ¬ block w.U w.O w.u w.W w.h → ¬ pos w.T w.W w.h → ¬ pos w.O w.U w.u → ¬ block w.U w.W w.h w.O w.u → pos w.O w.W w.U → ¬ block w.T w.W w.h w.O w.u → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
  let x11 : ¬ wall w.h w.W w.O w.u := (fun bad => d129 w bad x2)
  let x12 : ¬ block w.T w.O w.u w.W w.h := (fun bad => d132 w bad x10)
  let x13 : ¬ wall w.O w.u w.W w.h := (fun bad => d123 w bad x0)
  let x14 : ¬ pos w.u w.W w.h := (fun bad => d373 w x3 bad x0 x5 x2 x10)
  let x15 : ¬ pos w.O w.h w.u := (fun bad => d284 w x8 bad x1 x0 x6 x2)
  let x16 : ¬ wall w.W w.h w.O w.u := (fun bad => d128 w bad x14)
  let x17 : ¬ wall w.u w.O w.W w.h := (fun bad => d126 w bad x15)
  d141 w x13 x17 x16 x11 x12 x9 x4 x7

lemma d558 (w : Witness) : ¬ pos w.T w.e w.H → pos w.O w.u w.W → pos w.O w.W w.T → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x8 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x9 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x10 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x4)
  let x11 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x5)
  let x12 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x5 x4 x7)
  let x13 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x12)
  let x14 : ¬ pos w.O w.H w.W := (fun bad => d547 w bad x2 x6 x4)
  let x15 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x14)
  let x16 : ¬ pos w.U w.W w.H := (fun bad => d543 w x14 bad x2 x4 x5 x6)
  let x17 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x16)
  let x18 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x13 bad x17 x15 x11 x10)
  let x19 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x18 bad)
  let x20 : ¬ pos w.O w.U w.H := (fun bad => d5 w bad x19)
  let x21 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x16)
  let x22 : ¬ pos w.T w.W w.H := (fun bad => d548 w bad x14 x4 x6)
  let x23 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x12)
  let x24 : ¬ pos w.U w.W w.E := (fun bad => d39 w x5 bad)
  let x25 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x24)
  let x26 : ¬ pos w.u w.W w.e := (fun bad => d69 w x6 bad)
  let x27 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x26)
  let x28 : ¬ pos w.u w.e w.H := (fun bad => d74 w x0 bad)
  let x29 : ¬ pos w.O w.H w.T := (fun bad => d552 w x0 bad x22 x2 x4)
  let x30 : ¬ pos w.T w.H w.u := (fun bad => d70 w bad x28)
  let x31 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d217 w x8 x30 bad x29)
  let x32 : wall w.H w.W w.U w.E := Classical.byContradiction (fun bad => d549 w x29 bad x22 x20 x21 x2 x23 x5)
  let x33 : ¬ meet w.O w.u w.W w.H := (fun bad => d171 w bad x1 x31)
  let x34 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d423 w bad x32 x3 x25)
  let x35 : meet w.u w.T w.W w.H := Classical.byContradiction (fun bad => d179 w x33 bad)
  let x36 : ¬ pos w.e w.H w.W := (fun bad => d183 w x9 x34 bad)
  let x37 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d553 w bad x34 x14 x4)
  let x38 : ¬ pos w.u w.H w.W := (fun bad => d176 w x35 bad x34)
  let x39 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x37 bad)
  d392 w x34 x39 x27 x36 x6 x38

lemma d559 (w : Witness) : pos w.O w.W w.T → pos w.O w.h w.T → ¬ pos w.T w.W w.U → ¬ pos w.T w.W w.h → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x8 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x9 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x10 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x11 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x12 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x13 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x14 : ¬ pos w.u w.W w.e := (fun bad => d69 w x6 bad)
  let x15 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x14)
  let x16 : ¬ pos w.T w.U w.u := (fun bad => d539 w bad x4 x5 x15)
  let x17 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x15 x2 x16)
  let x18 : ¬ block w.U w.O w.u w.W w.h := (fun bad => d137 w bad x17)
  let x19 : ¬ pos w.O w.U w.u := (fun bad => d204 w bad x16 x8 x9)
  let x20 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x5 x4 x9)
  let x21 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d138 w bad x20)
  let x22 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x20)
  let x23 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x20)
  let x24 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d208 w x7 x5 bad x4)
  let x25 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d133 w bad x4)
  let x26 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x4)
  let x27 : ¬ pos w.U w.W w.E := (fun bad => d39 w x5 bad)
  let x28 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x27)
  let x29 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x5)
  let x30 : ¬ pos w.O w.H w.W := (fun bad => d547 w bad x0 x6 x4)
  let x31 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x30)
  let x32 : ¬ pos w.U w.W w.H := (fun bad => d543 w x30 bad x0 x4 x5 x6)
  let x33 : ¬ pos w.T w.W w.H := (fun bad => d548 w bad x30 x4 x6)
  let x34 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x32)
  let x35 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x32)
  let x36 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x23 bad x34 x31 x29 x26)
  let x37 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x36 bad)
  let x38 : ¬ pos w.O w.U w.H := (fun bad => d5 w bad x37)
  let x39 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d429 w x24 x35 bad x27 x2)
  let x40 : ¬ pos w.O w.h w.E := (fun bad => d201 w x10 x0 x39 x1 bad)
  let x41 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d281 w x1 x39 x11 bad x4 x40)
  let x42 : ¬ pos w.O w.h w.W := (fun bad => d12 w x41 bad)
  let x43 : ¬ pos w.O w.h w.U := (fun bad => d556 w bad x0 x1 x24)
  let x44 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d557 w bad x43 x42 x0 x18 x3 x19 x21 x24 x25 x15)
  let x45 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d558 w bad x44 x0 x2 x4 x5 x6)
  let x46 : ¬ pos w.T w.e w.W := (fun bad => d180 w x12 bad x45)
  let x47 : ¬ pos w.T w.H w.W := (fun bad => d553 w x46 bad x30 x4)
  let x48 : ¬ wall w.H w.W w.U w.E := (fun bad => d423 w x47 bad x2 x28)
  let x49 : pos w.O w.T w.H := Classical.byContradiction (fun bad => d335 w x0 x45 bad x46 x13 x47)
  let x50 : pos w.O w.H w.T := Classical.byContradiction (fun bad => d549 w bad x48 x33 x38 x35 x0 x22 x5)
  d2 w x49 x50

lemma d560 (w : Witness) : ¬ pos w.U w.E w.W → ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x7 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x8 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d208 w x6 x4 bad x3)
  let x9 : ¬ pos w.U w.W w.E := (fun bad => d39 w x4 bad)
  let x10 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x9)
  let x11 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x0)
  let x12 : pos w.O w.h w.T := Classical.byContradiction (fun bad => d542 w x11 bad x1 x2 x3 x4 x5)
  let x13 : ¬ pos w.O w.W w.T := (fun bad => d559 w bad x12 x11 x1 x3 x4 x5)
  let x14 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x10 x13 x7)
  let x15 : wall w.W w.H w.U w.E := Classical.byContradiction (fun bad => d429 w x8 bad x14 x9 x11)
  let x16 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d523 w x15 x14 x8 x9 bad)
  let x17 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d540 w bad x15 x0 x3 x4 x5)
  d11 w x16 x17

lemma d561 (w : Witness) : pos w.O w.h w.T → ¬ pos w.O w.u w.W → pos w.O w.W w.E → pos w.O w.W w.T → ¬ pos w.T w.W w.h → ¬ pos w.O w.U w.u → ¬ block w.U w.W w.h w.O w.u → pos w.O w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 =>
  let x10 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x11 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x12 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d133 w bad x8)
  let x13 : ¬ pos w.O w.h w.U := (fun bad => d556 w bad x3 x0 x7)
  let x14 : ¬ pos w.O w.h w.E := (fun bad => d201 w x10 x3 x2 x0 bad)
  let x15 : ¬ block w.U w.O w.u w.W w.h := (fun bad => d136 w bad x13)
  let x16 : pos w.O w.h w.W := Classical.byContradiction (fun bad => d557 w x1 x13 bad x3 x15 x4 x5 x6 x7 x12 x9)
  let x17 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d281 w x0 x2 x11 bad x8 x14)
  d12 w x17 x16

lemma d562 (w : Witness) : ¬ pos w.T w.W w.h → ¬ pos w.T w.h w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x9 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x10 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x11 : ¬ pos w.u w.W w.e := (fun bad => d69 w x4 bad)
  let x12 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x11)
  let x13 : ¬ pos w.T w.U w.u := (fun bad => d539 w bad x2 x3 x12)
  let x14 : ¬ pos w.U w.u w.e := (fun bad => d58 w x13 bad)
  let x15 : ¬ pos w.T w.e w.U := (fun bad => d60 w bad x14)
  let x16 : ¬ pos w.U w.W w.e := (fun bad => d243 w bad x4 x3 x15)
  let x17 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d167 w bad x16)
  let x18 : ¬ pos w.O w.U w.u := (fun bad => d204 w bad x13 x10 x6)
  let x19 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x3 x2 x6)
  let x20 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d138 w bad x19)
  let x21 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x19)
  let x22 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x19)
  let x23 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d208 w x5 x3 bad x2)
  let x24 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x2)
  let x25 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x3)
  let x26 : ¬ pos w.U w.W w.E := (fun bad => d39 w x3 bad)
  let x27 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d560 w bad x0 x1 x2 x3 x4)
  let x28 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d37 w bad x27)
  let x29 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x27)
  let x30 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d291 w x9 x28 bad x13 x6 x12)
  let x31 : ¬ pos w.T w.h w.U := (fun bad => d555 w x29 bad x1 x3)
  let x32 : ¬ pos w.O w.H w.W := (fun bad => d547 w bad x30 x4 x2)
  let x33 : ¬ pos w.T w.u w.h := (fun bad => d554 w x31 bad x0 x1 x2 x3 x4)
  let x34 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x32)
  let x35 : ¬ pos w.U w.W w.H := (fun bad => d543 w x32 bad x30 x2 x3 x4)
  let x36 : ¬ pos w.T w.W w.H := (fun bad => d548 w bad x32 x2 x4)
  let x37 : ¬ pos w.U w.u w.h := (fun bad => d241 w bad x33 x31 x13)
  let x38 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x35)
  let x39 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x35)
  let x40 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d163 w bad x37)
  let x41 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x22 bad x38 x34 x25 x24)
  let x42 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x41 bad)
  let x43 : ¬ pos w.O w.U w.H := (fun bad => d5 w bad x42)
  let x44 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d551 w bad x36 x43 x35 x30 x28 x2 x3)
  let x45 : ¬ pos w.e w.H w.W := (fun bad => d183 w x7 x44 bad)
  let x46 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d553 w bad x44 x32 x2)
  let x47 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x46 bad)
  let x48 : ¬ pos w.T w.e w.H := (fun bad => d180 w x7 x46 bad)
  let x49 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x46 x36 x12 x48)
  let x50 : ¬ pos w.O w.H w.T := (fun bad => d340 w bad x46 x8 x36 x2 x48)
  let x51 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d392 w x44 x47 x12 x45 x4 bad)
  let x52 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d217 w x9 x49 bad x50)
  let x53 : wall w.H w.W w.U w.E := Classical.byContradiction (fun bad => d549 w x50 bad x36 x43 x39 x30 x21 x3)
  let x54 : ¬ meet w.u w.T w.W w.H := (fun bad => d176 w bad x51 x44)
  let x55 : pos w.E w.H w.W := Classical.byContradiction (fun bad => d110 w x53 bad)
  let x56 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x54)
  let x57 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d383 w x23 x55 bad x35 x32 x26)
  let x58 : ¬ pos w.O w.u w.W := (fun bad => d171 w x56 bad x52)
  let x59 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d150 w bad x58)
  let x60 : ¬ pos w.O w.h w.T := (fun bad => d561 w bad x58 x57 x30 x0 x18 x20 x23 x2 x12)
  let x61 : ¬ pos w.O w.h w.W := (fun bad => d231 w bad x1 x60 x2)
  let x62 : ¬ pos w.T w.h w.u := (fun bad => d327 w x30 bad x60 x12 x10 x1)
  let x63 : ¬ pos w.O w.h w.u := (fun bad => d280 w x30 bad x60 x58 x10 x61)
  let x64 : block w.O w.W w.h w.u w.e := Classical.byContradiction (fun bad => d483 w x62 x1 x40 x17 x0 x59 bad x4)
  d156 w x64 x63

lemma d563 (w : Witness) : ¬ pos w.T w.h w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x6 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d208 w x5 x2 bad x1)
  let x7 : ¬ pos w.U w.W w.E := (fun bad => d39 w x2 bad)
  let x8 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x7)
  let x9 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d562 w bad x0 x1 x2 x3)
  let x10 : ¬ pos w.E w.W w.h := (fun bad => d199 w x4 x9 bad)
  let x11 : ¬ pos w.T w.E w.W := (fun bad => d447 w x9 bad)
  let x12 : ¬ pos w.T w.h w.E := (fun bad => d262 w bad x10 x0 x8)
  let x13 : ¬ pos w.U w.E w.W := (fun bad => d41 w x11 bad)
  let x14 : ¬ pos w.U w.h w.E := (fun bad => d48 w x12 bad)
  let x15 : ¬ pos w.T w.W w.U := (fun bad => d36 w bad x13)
  let x16 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x14)
  let x17 : ¬ pos w.O w.W w.h := (fun bad => d465 w x9 bad x15 x0)
  let x18 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d248 w x9 bad x16 x15)
  let x19 : ¬ pos w.O w.T w.h := (fun bad => d232 w bad x0 x17 x1)
  let x20 : ¬ meet w.U w.T w.W w.h := (fun bad => d192 w bad x18 x9)
  let x21 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x5 x16 bad x19)
  let x22 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x20)
  d188 w x22 x6 x21

lemma d564 (w : Witness) : ¬ pos w.O w.W w.E → ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x6 : ¬ pos w.U w.E w.W := (fun bad => d37 w x1 bad)
  let x7 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d208 w x5 x3 bad x2)
  let x8 : ¬ pos w.U w.W w.E := (fun bad => d39 w x3 bad)
  let x9 : wall w.W w.H w.U w.E := Classical.byContradiction (fun bad => d429 w x7 bad x0 x8 x1)
  let x10 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d523 w x9 x0 x7 x8 bad)
  let x11 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d540 w bad x9 x6 x2 x3 x4)
  d11 w x10 x11

lemma d565 (w : Witness) : ¬ pos w.O w.u w.W → ¬ pos w.O w.h w.W → ¬ pos w.O w.h w.T → pos w.O w.W w.T → ¬ block w.U w.O w.u w.W w.h → ¬ pos w.T w.W w.h → ¬ block w.U w.W w.h w.O w.u → ¬ block w.T w.W w.h w.O w.u → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x10 : ¬ wall w.h w.W w.O w.u := (fun bad => d129 w bad x1)
  let x11 : ¬ block w.T w.O w.u w.W w.h := (fun bad => d132 w bad x8)
  let x12 : ¬ wall w.O w.u w.W w.h := (fun bad => d123 w bad x0)
  let x13 : ¬ pos w.O w.h w.u := (fun bad => d280 w x3 bad x2 x0 x9 x1)
  let x14 : ¬ pos w.u w.W w.h := (fun bad => d373 w x3 bad x0 x5 x1 x8)
  let x15 : ¬ wall w.u w.O w.W w.h := (fun bad => d126 w bad x13)
  let x16 : ¬ wall w.W w.h w.O w.u := (fun bad => d128 w bad x14)
  d141 w x12 x15 x16 x10 x11 x7 x4 x6

lemma d566 (w : Witness) : ¬ pos w.T w.W w.U → ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x5 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x6 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x9 : pos w.T w.h w.W := Classical.byContradiction (fun bad => d563 w bad x1 x2 x3)
  let x10 : ¬ pos w.E w.h w.W := (fun bad => d200 w x5 x9 bad)
  let x11 : ¬ pos w.T w.W w.h := (fun bad => d20 w bad x9)
  let x12 : ¬ pos w.u w.W w.e := (fun bad => d69 w x3 bad)
  let x13 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x12)
  let x14 : ¬ pos w.T w.U w.u := (fun bad => d539 w bad x1 x2 x13)
  let x15 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x2 x1 x4)
  let x16 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d138 w bad x15)
  let x17 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x15)
  let x18 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x15)
  let x19 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d133 w bad x1)
  let x20 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x1)
  let x21 : ¬ pos w.U w.W w.E := (fun bad => d39 w x2 bad)
  let x22 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x21)
  let x23 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x2)
  let x24 : ¬ pos w.U w.E w.W := (fun bad => d37 w x0 bad)
  let x25 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x13 x0 x14)
  let x26 : ¬ block w.U w.O w.u w.W w.h := (fun bad => d137 w bad x25)
  let x27 : pos w.O w.W w.E := Classical.byContradiction (fun bad => d564 w bad x0 x1 x2 x3)
  let x28 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d219 w x27 x22 bad x6)
  let x29 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d377 w x27 x9 bad x22 x1 x10)
  let x30 : ¬ pos w.O w.H w.W := (fun bad => d547 w bad x28 x3 x1)
  let x31 : ¬ pos w.O w.h w.T := (fun bad => d559 w x28 bad x0 x11 x1 x2 x3)
  let x32 : ¬ pos w.O w.h w.W := (fun bad => d12 w x29 bad)
  let x33 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x30)
  let x34 : ¬ pos w.U w.W w.H := (fun bad => d543 w x30 bad x28 x1 x2 x3)
  let x35 : ¬ pos w.T w.W w.H := (fun bad => d548 w bad x30 x1 x3)
  let x36 : ¬ wall w.W w.H w.U w.E := (fun bad => d540 w x30 bad x24 x1 x2 x3)
  let x37 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x34)
  let x38 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x18 bad x37 x33 x23 x20)
  let x39 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x38 bad)
  let x40 : ¬ pos w.O w.U w.H := (fun bad => d5 w bad x39)
  let x41 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d565 w bad x32 x31 x28 x26 x11 x16 x19 x13)
  let x42 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d558 w bad x41 x28 x0 x1 x2 x3)
  let x43 : ¬ pos w.T w.e w.W := (fun bad => d180 w x7 bad x42)
  let x44 : ¬ pos w.T w.H w.W := (fun bad => d553 w x43 bad x30 x1)
  let x45 : ¬ wall w.H w.W w.U w.E := (fun bad => d423 w x44 bad x0 x22)
  let x46 : pos w.O w.T w.H := Classical.byContradiction (fun bad => d335 w x28 x42 bad x43 x8 x44)
  let x47 : pos w.O w.H w.T := Classical.byContradiction (fun bad => d549 w bad x45 x35 x40 x36 x28 x17 x2)
  d2 w x46 x47

lemma d567 (w : Witness) : ¬ pos w.O w.T w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x4 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x5 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x6 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x9 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x10 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x1)
  let x11 : ¬ pos w.u w.W w.e := (fun bad => d69 w x2 bad)
  let x12 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x11)
  let x13 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d100 w bad x0)
  let x14 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d133 w bad x0)
  let x15 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d208 w x3 x1 bad x0)
  let x16 : ¬ pos w.O w.U w.W := (fun bad => d207 w bad x1 x0 x5)
  let x17 : ¬ wall w.O w.U w.W w.H := (fun bad => d90 w bad x16)
  let x18 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d138 w bad x16)
  let x19 : ¬ pos w.T w.U w.u := (fun bad => d539 w bad x0 x1 x12)
  let x20 : ¬ pos w.O w.U w.u := (fun bad => d204 w bad x19 x4 x5)
  let x21 : pos w.T w.h w.W := Classical.byContradiction (fun bad => d563 w bad x0 x1 x2)
  let x22 : ¬ pos w.T w.W w.h := (fun bad => d20 w bad x21)
  let x23 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d566 w bad x0 x1 x2)
  let x24 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x23 bad)
  let x25 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d291 w x9 x23 bad x19 x5 x12)
  let x26 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x24)
  let x27 : ¬ pos w.O w.H w.W := (fun bad => d547 w bad x25 x2 x0)
  let x28 : ¬ pos w.T w.E w.h := (fun bad => d197 w x6 x26 bad)
  let x29 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x27)
  let x30 : ¬ pos w.U w.W w.H := (fun bad => d543 w x27 bad x25 x0 x1 x2)
  let x31 : ¬ pos w.T w.W w.H := (fun bad => d548 w bad x27 x0 x2)
  let x32 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x26 x22 x1 x28)
  let x33 : ¬ wall w.W w.H w.O w.U := (fun bad => d95 w bad x30)
  let x34 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x23 bad x22 x32)
  let x35 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x17 bad x33 x29 x10 x13)
  let x36 : ¬ meet w.U w.T w.W w.h := (fun bad => d193 w bad x34 x21)
  let x37 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d93 w x35 bad)
  let x38 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x36)
  let x39 : ¬ pos w.O w.U w.H := (fun bad => d5 w bad x37)
  let x40 : ¬ pos w.O w.h w.W := (fun bad => d190 w x38 bad x34)
  let x41 : ¬ pos w.O w.h w.U := (fun bad => d188 w x38 x15 bad)
  let x42 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d551 w bad x31 x39 x30 x25 x23 x0 x1)
  let x43 : ¬ block w.U w.O w.u w.W w.h := (fun bad => d136 w bad x41)
  let x44 : ¬ pos w.e w.H w.W := (fun bad => d183 w x7 x42 bad)
  let x45 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d553 w bad x42 x27 x0)
  let x46 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d557 w bad x41 x40 x25 x43 x22 x20 x18 x15 x14 x12)
  let x47 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x45 bad)
  let x48 : ¬ pos w.T w.e w.H := (fun bad => d180 w x7 x45 bad)
  let x49 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x45 x31 x12 x48)
  let x50 : ¬ pos w.O w.H w.T := (fun bad => d340 w bad x45 x8 x31 x0 x48)
  let x51 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d392 w x42 x47 x12 x44 x2 bad)
  let x52 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d217 w x9 x49 bad x50)
  let x53 : ¬ meet w.u w.T w.W w.H := (fun bad => d176 w bad x51 x42)
  let x54 : ¬ meet w.O w.u w.W w.H := (fun bad => d171 w bad x46 x52)
  d179 w x54 x53

lemma d568 (w : Witness) : block w.O w.u w.e w.W w.h → ¬ pos w.O w.T w.h → False :=
  fun x0 x1 =>
  let x2 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x3 : ¬ pos w.O w.e w.u := (fun bad => d534 w bad)
  let x4 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x5 : pos w.O w.u w.h := Classical.byContradiction (fun bad => d151 w x0 bad)
  let x6 : pos w.O w.e w.h := Classical.byContradiction (fun bad => d153 w x0 bad)
  let x7 : pos w.O w.h w.e := Classical.byContradiction (fun bad => d277 w x4 x5 x1 x3 x2 bad)
  d10 w x6 x7

lemma d569 (w : Witness) : block w.O w.W w.h w.u w.e → ¬ pos w.O w.W w.T → False :=
  fun x0 x1 =>
  let x2 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x3 : ¬ pos w.O w.e w.u := (fun bad => d534 w bad)
  let x4 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x5 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d154 w x0 bad)
  let x6 : pos w.O w.W w.e := Classical.byContradiction (fun bad => d155 w x0 bad)
  let x7 : pos w.O w.e w.W := Classical.byContradiction (fun bad => d276 w x4 x5 x1 x3 x2 bad)
  d9 w x7 x6

lemma d570 (w : Witness) : ¬ pos w.T w.W w.H → ¬ pos w.O w.H w.W → ¬ pos w.O w.u w.W → pos w.T w.W w.u → pos w.O w.T w.W → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x7 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x3 bad)
  let x8 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x7)
  let x9 : ¬ pos w.T w.e w.H := (fun bad => d180 w x6 x8 bad)
  let x10 : ¬ pos w.u w.e w.H := (fun bad => d74 w x9 bad)
  let x11 : ¬ pos w.T w.H w.u := (fun bad => d70 w bad x10)
  let x12 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d251 w x3 bad x0 x11)
  d367 w x4 x12 x2 x0 x1 x5

lemma d571 (w : Witness) : pos w.T w.W w.H → ¬ pos w.T w.e w.H → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x4 : ¬ pos w.e w.W w.H := (fun bad => d182 w x3 x0 bad)
  d264 w x0 x4 x1 x2

lemma d572 (w : Witness) : pos w.O w.H w.W → ¬ pos w.T w.U w.H → ¬ pos w.T w.W w.H → pos w.T w.W w.u → ¬ pos w.T w.u w.U → ¬ pos w.T w.W w.U → ¬ pos w.O w.W w.T → ¬ pos w.T w.U w.W → ¬ pos w.T w.u w.W → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x10 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x11 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x12 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x13 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x3 bad)
  let x14 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x13)
  let x15 : ¬ pos w.T w.e w.H := (fun bad => d180 w x10 x14 bad)
  let x16 : ¬ pos w.u w.e w.H := (fun bad => d74 w x15 bad)
  let x17 : ¬ pos w.T w.H w.u := (fun bad => d70 w bad x16)
  let x18 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d251 w x3 bad x2 x17)
  let x19 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x5)
  let x20 : ¬ pos w.U w.W w.E := (fun bad => d39 w x7 bad)
  let x21 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x20)
  let x22 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x21 x6 x9)
  let x23 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x7)
  let x24 : ¬ pos w.T w.H w.W := (fun bad => d503 w x18 bad x0)
  let x25 : ¬ pos w.O w.W w.H := (fun bad => d11 w bad x0)
  let x26 : ¬ pos w.O w.T w.H := (fun bad => d324 w bad x3 x11 x24 x6 x17)
  let x27 : ¬ pos w.T w.H w.U := (fun bad => d454 w x3 bad x4 x7 x24 x8 x2)
  let x28 : ¬ pos w.U w.H w.W := (fun bad => d246 w bad x24 x1 x5)
  let x29 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x25)
  let x30 : ¬ pos w.O w.U w.H := (fun bad => d210 w bad x1 x26 x12)
  let x31 : ¬ pos w.U w.W w.H := (fun bad => d245 w bad x2 x27 x7)
  let x32 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x28)
  let x33 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x30)
  let x34 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x31)
  let x35 : wall w.U w.O w.W w.H := Classical.byContradiction (fun bad => d102 w x33 bad x29 x32 x23 x19)
  let x36 : ¬ pos w.O w.W w.U := (fun bad => d429 w bad x34 x22 x20 x5)
  d92 w x35 x36

lemma d573 (w : Witness) : pos w.O w.T w.H → pos w.O w.u w.W → pos w.O w.u w.H → pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ meet w.u w.T w.W w.H := (fun bad => d177 w bad x1 x2 x3 x0)
  let x5 : ¬ meet w.O w.u w.W w.H := (fun bad => d171 w bad x1 x2)
  d179 w x5 x4

lemma d574 (w : Witness) : pos w.T w.U w.u → ¬ pos w.T w.W w.U → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x5 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d567 w bad x2 x3)
  let x9 : ¬ pos w.O w.W w.T := (fun bad => d1 w x8 bad)
  let x10 : ¬ pos w.u w.W w.e := (fun bad => d69 w x3 bad)
  let x11 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x10)
  let x12 : ¬ pos w.T w.u w.U := (fun bad => d13 w x0 bad)
  let x13 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d298 w x8 x0 x6 bad x5 x1)
  let x14 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d400 w x4 x0 x6 x5 bad)
  let x15 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x13 bad)
  let x16 : ¬ pos w.T w.U w.e := (fun bad => d14 w bad x14)
  let x17 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x15)
  let x18 : ¬ pos w.T w.e w.H := (fun bad => d180 w x7 x17 bad)
  let x19 : ¬ pos w.u w.e w.H := (fun bad => d74 w x18 bad)
  let x20 : ¬ pos w.T w.H w.u := (fun bad => d70 w bad x19)
  let x21 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x18 x3)
  let x22 : ¬ pos w.T w.U w.H := (fun bad => d353 w bad x17 x16 x21 x1 x18)
  let x23 : ¬ pos w.u w.W w.H := (fun bad => d250 w bad x21 x20 x11)
  let x24 : ¬ pos w.O w.H w.W := (fun bad => d572 w bad x22 x21 x13 x12 x1 x9 x2 x11)
  let x25 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d570 w x21 x24 bad x13 x8 x11)
  let x26 : pos w.O w.T w.H := Classical.byContradiction (fun bad => d230 w x8 x21 x24 bad)
  let x27 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d236 w x25 x23 x24 bad)
  d573 w x26 x25 x27 x8

lemma d575 (w : Witness) : pos w.O w.T w.H → meet w.u w.T w.W w.H → pos w.O w.u w.W → ¬ block w.U w.u w.e w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.W w.h → pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 x8 =>
  let x9 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x10 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x11 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x12 : ¬ pos w.O w.W w.T := (fun bad => d1 w x7 bad)
  let x13 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d569 w bad x12)
  let x14 : ¬ pos w.O w.H w.T := (fun bad => d2 w x0 bad)
  let x15 : ¬ pos w.O w.u w.H := (fun bad => d573 w x0 x2 bad x7)
  let x16 : pos w.T w.H w.u := Classical.byContradiction (fun bad => d217 w x9 bad x15 x14)
  let x17 : pos w.u w.e w.H := Classical.byContradiction (fun bad => d70 w x16 bad)
  let x18 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d74 w bad x17)
  let x19 : ¬ pos w.T w.e w.W := (fun bad => d180 w x10 bad x18)
  let x20 : ¬ pos w.u w.e w.W := (fun bad => d67 w x19 bad)
  let x21 : ¬ pos w.T w.H w.W := (fun bad => d476 w x6 x3 x5 x4 x19 bad x13 x8)
  let x22 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x20)
  let x23 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d323 w x7 x16 x14 x22 x11 bad)
  let x24 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d253 w x16 bad x21 x22)
  d175 w x1 x24 x23

lemma d576 (w : Witness) : pos w.T w.W w.H → meet w.u w.T w.W w.H → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x4 : ¬ pos w.T w.H w.W := (fun bad => d19 w x0 bad)
  let x5 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d571 w x0 bad x2)
  let x6 : ¬ pos w.u w.W w.H := (fun bad => d175 w x1 bad x0)
  let x7 : pos w.u w.e w.H := Classical.byContradiction (fun bad => d73 w x5 bad)
  let x8 : ¬ pos w.T w.e w.W := (fun bad => d180 w x3 bad x5)
  let x9 : pos w.T w.H w.u := Classical.byContradiction (fun bad => d71 w bad x7)
  let x10 : ¬ pos w.u w.e w.W := (fun bad => d67 w x8 bad)
  let x11 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d253 w x9 x6 x4 bad)
  d62 w x11 x10

lemma d577 (w : Witness) : pos w.T w.H w.W → pos w.O w.H w.W → ¬ block w.U w.u w.e w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ block w.O w.W w.h w.u w.e → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x9 : ¬ pos w.u w.W w.e := (fun bad => d69 w x7 bad)
  let x10 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x9)
  let x11 : ¬ pos w.e w.H w.W := (fun bad => d183 w x8 x0 bad)
  let x12 : ¬ pos w.u w.H w.W := (fun bad => d503 w bad x0 x1)
  let x13 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d476 w x5 x2 x4 x3 bad x0 x6 x7)
  let x14 : ¬ pos w.u w.e w.W := (fun bad => d392 w x0 bad x10 x11 x7 x12)
  d66 w x13 x14

lemma d578 (w : Witness) : pos w.O w.W w.U → ¬ pos w.O w.W w.H → ¬ pos w.T w.W w.U → ¬ pos w.O w.W w.E → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : wall w.W w.H w.U w.E := Classical.byContradiction (fun bad => d429 w x0 bad x3 x4 x2)
  d523 w x5 x3 x0 x4 x1

lemma d579 (w : Witness) : pos w.O w.u w.W → ¬ pos w.T w.W w.U → ¬ block w.U w.u w.e w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x9 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x10 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x11 : ¬ pos w.u w.W w.e := (fun bad => d69 w x7 bad)
  let x12 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x11)
  let x13 : ¬ pos w.T w.U w.u := (fun bad => d574 w bad x1 x6 x7)
  let x14 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x12 x1 x13)
  let x15 : ¬ pos w.O w.U w.u := (fun bad => d204 w bad x13 x9 x10)
  let x16 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x1)
  let x17 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d567 w bad x6 x7)
  let x18 : ¬ pos w.O w.W w.T := (fun bad => d1 w x17 bad)
  let x19 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d569 w bad x18)
  let x20 : ¬ pos w.U w.W w.E := (fun bad => d39 w x6 bad)
  let x21 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x20)
  let x22 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x21 x18 x8)
  let x23 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x6)
  let x24 : ¬ meet w.O w.u w.W w.H := (fun bad => d431 w bad x0 x14 x15 x22 x6 x1)
  let x25 : meet w.u w.T w.W w.H := Classical.byContradiction (fun bad => d179 w x24 bad)
  let x26 : ¬ pos w.O w.T w.H := (fun bad => d575 w bad x25 x0 x2 x3 x4 x5 x17 x7)
  let x27 : ¬ pos w.T w.W w.H := (fun bad => d576 w bad x25 x7)
  let x28 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d230 w x17 x27 bad x26)
  let x29 : ¬ pos w.O w.W w.H := (fun bad => d229 w bad x27 x26 x18)
  let x30 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x29)
  let x31 : ¬ pos w.T w.H w.W := (fun bad => d577 w bad x28 x2 x3 x4 x5 x19 x7)
  let x32 : ¬ pos w.O w.W w.U := (fun bad => d578 w bad x29 x1 x22 x20)
  let x33 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x32)
  let x34 : ¬ pos w.U w.H w.W := (fun bad => d364 w x17 bad x32 x31 x29 x1)
  let x35 : ¬ pos w.O w.U w.H := (fun bad => d272 w x17 bad x26 x32 x10 x29)
  let x36 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x34)
  let x37 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x35)
  d102 w x37 x33 x30 x36 x23 x16

lemma d580 (w : Witness) : ¬ pos w.T w.W w.U → ¬ block w.U w.u w.e w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x8 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x9 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x10 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x11 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x12 : ¬ pos w.U w.W w.E := (fun bad => d39 w x5 bad)
  let x13 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x12)
  let x14 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d567 w bad x5 x6)
  let x15 : ¬ pos w.O w.W w.T := (fun bad => d1 w x14 bad)
  let x16 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x13 x15 x7)
  let x17 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x5)
  let x18 : ¬ pos w.u w.W w.e := (fun bad => d69 w x6 bad)
  let x19 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x18)
  let x20 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x0)
  let x21 : ¬ pos w.T w.U w.u := (fun bad => d574 w bad x0 x5 x6)
  let x22 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x19 x0 x21)
  let x23 : ¬ pos w.O w.u w.W := (fun bad => d579 w bad x0 x1 x2 x3 x4 x5 x6)
  let x24 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d214 w x8 bad x23 x15)
  let x25 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x24 bad)
  let x26 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x25)
  let x27 : ¬ pos w.T w.e w.H := (fun bad => d180 w x9 x26 bad)
  let x28 : ¬ pos w.u w.e w.H := (fun bad => d74 w x27 bad)
  let x29 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x27 x6)
  let x30 : ¬ pos w.T w.H w.u := (fun bad => d70 w bad x28)
  let x31 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d570 w x29 bad x23 x24 x14 x19)
  let x32 : ¬ pos w.u w.W w.H := (fun bad => d250 w bad x29 x30 x19)
  let x33 : ¬ pos w.T w.H w.W := (fun bad => d546 w bad x30 x24 x31)
  let x34 : ¬ pos w.O w.W w.H := (fun bad => d11 w bad x31)
  let x35 : ¬ pos w.O w.T w.H := (fun bad => d324 w bad x24 x10 x33 x15 x30)
  let x36 : ¬ pos w.U w.H w.W := (fun bad => d390 w x24 bad x33 x22 x0 x32)
  let x37 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x34)
  let x38 : ¬ pos w.O w.W w.U := (fun bad => d578 w bad x34 x0 x16 x12)
  let x39 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x36)
  let x40 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x38)
  let x41 : ¬ pos w.O w.U w.H := (fun bad => d272 w x14 bad x35 x38 x11 x34)
  let x42 : wall w.O w.U w.W w.H := Classical.byContradiction (fun bad => d102 w bad x40 x37 x39 x17 x20)
  d91 w x42 x41

lemma d581 (w : Witness) : ¬ block w.U w.u w.e w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ block w.U w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x8 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x9 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x10 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d567 w bad x4 x5)
  let x11 : ¬ pos w.O w.W w.T := (fun bad => d1 w x10 bad)
  let x12 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d569 w bad x11)
  let x13 : ¬ pos w.u w.W w.e := (fun bad => d69 w x5 bad)
  let x14 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x13)
  let x15 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d580 w bad x0 x1 x2 x3 x4 x5)
  let x16 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x15 bad)
  let x17 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d291 w x7 x15 x11 bad x6 x14)
  let x18 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x16)
  let x19 : ¬ pos w.T w.u w.U := (fun bad => d13 w x17 bad)
  let x20 : ¬ pos w.T w.E w.h := (fun bad => d197 w x8 x18 bad)
  let x21 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x18 x3 x4 x20)
  let x22 : ¬ pos w.O w.T w.h := (fun bad => d334 w bad x18 x9 x3 x11 x20)
  let x23 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x15 bad x3 x21)
  let x24 : ¬ pos w.T w.h w.u := (fun bad => d350 w x15 bad x21 x14 x19 x3)
  let x25 : pos w.O w.h w.W := Classical.byContradiction (fun bad => d234 w x10 x3 bad x22)
  let x26 : ¬ meet w.O w.U w.W w.h := (fun bad => d190 w bad x25 x23)
  let x27 : pos w.T w.h w.W := Classical.byContradiction (fun bad => d483 w x24 bad x0 x2 x3 x1 x12 x5)
  let x28 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d196 w x26 bad)
  d193 w x28 x23 x27

lemma d582 (w : Witness) : pos w.T w.W w.U → pos w.U w.e w.h → ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x6 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x7 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x8 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x9 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x10 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x11 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x12 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d567 w bad x3 x4)
  let x13 : ¬ pos w.O w.W w.T := (fun bad => d1 w x12 bad)
  let x14 : ¬ pos w.u w.W w.e := (fun bad => d69 w x4 bad)
  let x15 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x14)
  let x16 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x0 bad)
  let x17 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d291 w x5 x0 x13 bad x8 x15)
  let x18 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x16)
  let x19 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d400 w x6 x17 x8 x7 bad)
  let x20 : ¬ pos w.T w.E w.h := (fun bad => d197 w x9 x18 bad)
  let x21 : ¬ pos w.T w.U w.e := (fun bad => d14 w bad x19)
  let x22 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x18 x2 x3 x20)
  let x23 : ¬ pos w.O w.T w.h := (fun bad => d334 w bad x18 x10 x2 x13 x20)
  let x24 : pos w.T w.e w.h := Classical.byContradiction (fun bad => d244 w x1 bad x22 x21)
  d343 w x12 x24 x23 x4 x11 x2

lemma d583 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ pos w.u w.W w.e := (fun bad => d69 w x3 bad)
  let x5 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x4)
  let x6 : pos w.U w.u w.W := Classical.byContradiction (fun bad => d162 w x0 bad)
  let x7 : pos w.U w.e w.h := Classical.byContradiction (fun bad => d165 w x0 bad)
  let x8 : ¬ pos w.T w.W w.U := (fun bad => d582 w bad x7 x1 x2 x3)
  let x9 : ¬ pos w.T w.U w.u := (fun bad => d574 w bad x8 x2 x3)
  d237 w x6 x5 x8 x9

lemma d584 (w : Witness) : ¬ pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.U w.u w.W → ¬ pos w.T w.W w.U → pos w.O w.u w.W → pos w.O w.T w.W → ¬ block w.T w.O w.U w.W w.H → ¬ pos w.U w.W w.E → False :=
  fun x0 x1 x2 x3 x4 x5 x6 x7 =>
  let x8 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x9 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x10 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x3)
  let x11 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x7)
  let x12 : ¬ pos w.O w.W w.T := (fun bad => d1 w x5 bad)
  let x13 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x11 x12 x8)
  let x14 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d230 w x5 x1 bad x0)
  let x15 : ¬ pos w.O w.W w.H := (fun bad => d229 w bad x1 x0 x12)
  let x16 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x15)
  let x17 : ¬ pos w.O w.W w.U := (fun bad => d578 w bad x15 x3 x13 x7)
  let x18 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x17)
  let x19 : ¬ pos w.O w.U w.H := (fun bad => d272 w x5 bad x0 x17 x9 x15)
  let x20 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x19)
  let x21 : wall w.H w.W w.O w.U := Classical.byContradiction (fun bad => d102 w x20 x18 x16 bad x6 x10)
  let x22 : pos w.U w.H w.W := Classical.byContradiction (fun bad => d97 w x21 bad)
  let x23 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d364 w x5 x22 x17 bad x15 x3)
  let x24 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d381 w x4 x22 x15 x2 x17 bad)
  d503 w x24 x23 x14

lemma d585 (w : Witness) : ¬ pos w.T w.W w.H → ¬ pos w.U w.u w.W → ¬ pos w.U w.W w.E → ¬ pos w.T w.W w.U → pos w.O w.u w.W → pos w.O w.T w.W → ¬ block w.T w.O w.U w.W w.H → False :=
  fun x0 x1 x2 x3 x4 x5 x6 =>
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x9 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x10 : pos w.O w.T w.H := Classical.byContradiction (fun bad => d584 w bad x0 x1 x3 x4 x5 x6 x2)
  let x11 : ¬ pos w.O w.H w.T := (fun bad => d2 w x10 bad)
  let x12 : ¬ pos w.O w.u w.H := (fun bad => d573 w x10 x4 bad x5)
  let x13 : pos w.T w.H w.u := Classical.byContradiction (fun bad => d217 w x9 bad x12 x11)
  let x14 : pos w.u w.e w.H := Classical.byContradiction (fun bad => d70 w x13 bad)
  let x15 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d323 w x5 x13 x11 bad x8 x0)
  let x16 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d74 w bad x14)
  let x17 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x15 bad)
  let x18 : ¬ pos w.T w.e w.W := (fun bad => d180 w x7 bad x16)
  d67 w x18 x17

lemma d586 (w : Witness) : ¬ pos w.T w.W w.U → pos w.O w.u w.W → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x5 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x6 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x7 : ¬ pos w.U w.W w.E := (fun bad => d39 w x2 bad)
  let x8 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x7)
  let x9 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d567 w bad x2 x3)
  let x10 : ¬ pos w.O w.W w.T := (fun bad => d1 w x9 bad)
  let x11 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x8 x10 x4)
  let x12 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x2)
  let x13 : ¬ pos w.u w.W w.e := (fun bad => d69 w x3 bad)
  let x14 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x13)
  let x15 : ¬ pos w.T w.U w.u := (fun bad => d574 w bad x0 x2 x3)
  let x16 : ¬ pos w.O w.U w.u := (fun bad => d204 w bad x15 x6 x5)
  let x17 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x14 x0 x15)
  let x18 : ¬ meet w.O w.u w.W w.H := (fun bad => d431 w bad x1 x17 x16 x11 x2 x0)
  let x19 : meet w.u w.T w.W w.H := Classical.byContradiction (fun bad => d179 w x18 bad)
  let x20 : ¬ pos w.T w.W w.H := (fun bad => d576 w bad x19 x3)
  d585 w x20 x17 x7 x0 x1 x9 x12

lemma d587 (w : Witness) : block w.O w.u w.e w.W w.h → ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x6 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d567 w bad x2 x3)
  let x7 : ¬ pos w.O w.W w.T := (fun bad => d1 w x6 bad)
  let x8 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d150 w x0 bad)
  let x9 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d568 w x0 bad)
  let x10 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d586 w bad x8 x2 x3)
  let x11 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x10 bad)
  let x12 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x11)
  let x13 : ¬ pos w.T w.E w.h := (fun bad => d197 w x4 x12 bad)
  d334 w x9 x12 x5 x1 x7 x13

lemma d588 (w : Witness) : block w.U w.W w.h w.u w.e → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x0 bad)
  let x4 : pos w.U w.W w.e := Classical.byContradiction (fun bad => d167 w x0 bad)
  let x5 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d243 w x4 x2 x1 bad)
  let x6 : pos w.T w.u w.U := Classical.byContradiction (fun bad => d418 w bad x1 x4 x3)
  let x7 : ¬ pos w.T w.U w.e := (fun bad => d14 w bad x5)
  let x8 : pos w.U w.e w.u := Classical.byContradiction (fun bad => d59 w x6 bad)
  d61 w x7 x8

lemma d589 (w : Witness) : ¬ pos w.T w.W w.h → ¬ block w.O w.u w.e w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d588 w bad x2 x3)
  let x5 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d583 w bad x0 x2 x3)
  d581 w x5 x1 x4 x0 x2 x3

lemma d590 (w : Witness) : ¬ pos w.T w.W w.U → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x4 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x5 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x6 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x7 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x8 : ¬ pos w.U w.W w.E := (fun bad => d39 w x1 bad)
  let x9 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x8)
  let x10 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d567 w bad x1 x2)
  let x11 : ¬ pos w.O w.W w.T := (fun bad => d1 w x10 bad)
  let x12 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x9 x11 x3)
  let x13 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d99 w bad x1)
  let x14 : ¬ pos w.u w.W w.e := (fun bad => d69 w x2 bad)
  let x15 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x14)
  let x16 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x0)
  let x17 : ¬ pos w.T w.U w.u := (fun bad => d574 w bad x0 x1 x2)
  let x18 : ¬ pos w.O w.u w.W := (fun bad => d586 w x0 bad x1 x2)
  let x19 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x15 x0 x17)
  let x20 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d214 w x4 bad x18 x11)
  let x21 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x20 bad)
  let x22 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x21)
  let x23 : ¬ pos w.T w.e w.H := (fun bad => d180 w x5 x22 bad)
  let x24 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x23 x2)
  let x25 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x22 x24 x15 x23)
  let x26 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d570 w x24 bad x18 x20 x10 x15)
  let x27 : ¬ pos w.u w.W w.H := (fun bad => d250 w bad x24 x25 x15)
  let x28 : ¬ pos w.T w.H w.W := (fun bad => d546 w bad x25 x20 x26)
  let x29 : ¬ pos w.O w.W w.H := (fun bad => d11 w bad x26)
  let x30 : ¬ pos w.O w.T w.H := (fun bad => d324 w bad x20 x6 x28 x11 x25)
  let x31 : ¬ pos w.U w.H w.W := (fun bad => d390 w x20 bad x28 x19 x0 x27)
  let x32 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x29)
  let x33 : ¬ pos w.O w.W w.U := (fun bad => d578 w bad x29 x0 x12 x8)
  let x34 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x31)
  let x35 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x33)
  let x36 : ¬ pos w.O w.U w.H := (fun bad => d272 w x10 bad x30 x33 x7 x29)
  let x37 : wall w.O w.U w.W w.H := Classical.byContradiction (fun bad => d102 w bad x35 x32 x34 x13 x16)
  d91 w x37 x36

lemma d591 (w : Witness) : ¬ pos w.T w.W w.h → ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d587 w bad x0 x1 x2)
  d589 w x0 x3 x1 x2

lemma d592 (w : Witness) : ¬ pos w.T w.U w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 =>
  let x2 : pos w.T w.W w.U := Classical.byContradiction (fun bad => d590 w bad x0 x1)
  let x3 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x2 bad)
  let x4 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x3)
  let x5 : ¬ pos w.T w.W w.h := (fun bad => d447 w bad x4)
  d591 w x5 x0 x1

lemma d593 (w : Witness) : block w.U w.W w.h w.u w.e → pos w.T w.U w.W → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x3 : ¬ pos w.T w.W w.U := (fun bad => d15 w x1 bad)
  let x4 : ¬ pos w.U w.E w.W := (fun bad => d37 w x3 bad)
  let x5 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x4)
  let x6 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x1 bad)
  let x7 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x6)
  let x8 : ¬ pos w.T w.h w.E := (fun bad => d198 w x2 x7 bad)
  let x9 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x8 x5)
  let x10 : ¬ pos w.U w.h w.E := (fun bad => d48 w x8 bad)
  let x11 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x10)
  let x12 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x1 bad x9 x11)
  let x13 : ¬ pos w.U w.h w.W := (fun bad => d26 w x12 bad)
  let x14 : pos w.U w.W w.u := Classical.byContradiction (fun bad => d166 w x0 bad)
  let x15 : pos w.U w.h w.u := Classical.byContradiction (fun bad => d168 w x0 bad)
  let x16 : ¬ pos w.T w.u w.U := (fun bad => d416 w bad x11 x0)
  let x17 : ¬ pos w.U w.u w.W := (fun bad => d21 w bad x14)
  d361 w x1 x15 x11 x17 x16 x13

lemma d594 (w : Witness) : block w.O w.W w.h w.u w.e → ¬ pos w.T w.W w.h → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x5 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x6 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x2)
  let x7 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x6 bad)
  let x8 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x7)
  let x9 : ¬ pos w.T w.h w.E := (fun bad => d198 w x3 x8 bad)
  let x10 : ¬ pos w.U w.h w.E := (fun bad => d48 w x9 bad)
  let x11 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x10)
  let x12 : ¬ pos w.T w.W w.U := (fun bad => d15 w x6 bad)
  let x13 : ¬ pos w.U w.E w.W := (fun bad => d37 w x12 bad)
  let x14 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x13)
  let x15 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x9 x14)
  let x16 : ¬ pos w.u w.W w.e := (fun bad => d69 w x2 bad)
  let x17 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x16)
  let x18 : pos w.O w.h w.u := Classical.byContradiction (fun bad => d156 w x0 bad)
  let x19 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d569 w x0 bad)
  let x20 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x19)
  let x21 : ¬ pos w.O w.h w.T := (fun bad => d313 w bad x6 x4 x1 x20 x11)
  let x22 : ¬ pos w.T w.h w.u := (fun bad => d327 w x19 bad x21 x17 x5 x15)
  d218 w x18 x22 x21 x5

lemma d595 (w : Witness) : block w.U w.u w.e w.W w.h → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x3 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x4 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x5 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x6 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x1)
  let x7 : ¬ pos w.T w.W w.U := (fun bad => d15 w x6 bad)
  let x8 : ¬ pos w.U w.E w.W := (fun bad => d37 w x7 bad)
  let x9 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x8)
  let x10 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x6 bad)
  let x11 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x10)
  let x12 : ¬ pos w.T w.h w.E := (fun bad => d198 w x2 x11 bad)
  let x13 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x12 x9)
  let x14 : ¬ pos w.U w.h w.E := (fun bad => d48 w x12 bad)
  let x15 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x14)
  let x16 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x6 bad x13 x15)
  let x17 : ¬ pos w.U w.h w.W := (fun bad => d26 w x16 bad)
  let x18 : ¬ pos w.u w.W w.e := (fun bad => d69 w x1 bad)
  let x19 : pos w.U w.e w.W := Classical.byContradiction (fun bad => d164 w x0 bad)
  let x20 : ¬ pos w.T w.e w.W := (fun bad => d462 w x0 x7 bad x18)
  let x21 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d440 w x0 x17 x6 bad)
  let x22 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d242 w x19 x20 x7 bad)
  let x23 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d400 w x3 x21 x5 x4 bad)
  d14 w x22 x23

lemma d596 (w : Witness) : block w.O w.u w.e w.W w.h → pos w.T w.U w.W → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x3 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x4 : ¬ pos w.O w.e w.u := (fun bad => d534 w bad)
  let x5 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x6 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x7 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x1 bad)
  let x8 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x7)
  let x9 : ¬ pos w.T w.h w.E := (fun bad => d198 w x2 x8 bad)
  let x10 : ¬ pos w.U w.h w.E := (fun bad => d48 w x9 bad)
  let x11 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x10)
  let x12 : ¬ pos w.T w.W w.U := (fun bad => d15 w x1 bad)
  let x13 : ¬ pos w.U w.E w.W := (fun bad => d37 w x12 bad)
  let x14 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x13)
  let x15 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x9 x14)
  let x16 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d150 w x0 bad)
  let x17 : pos w.O w.e w.W := Classical.byContradiction (fun bad => d152 w x0 bad)
  let x18 : pos w.O w.T w.h := Classical.byContradiction (fun bad => d568 w x0 bad)
  let x19 : ¬ pos w.O w.W w.u := (fun bad => d7 w x16 bad)
  let x20 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d315 w x18 x1 x3 x15 bad x11)
  let x21 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d275 w x6 x17 x5 x19 bad x4)
  d1 w x21 x20

lemma d597 (w : Witness) : ¬ pos w.T w.W w.h → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x3 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x1)
  let x4 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d596 w bad x3)
  let x5 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d595 w bad x1)
  let x6 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d593 w bad x3)
  let x7 : ¬ pos w.T w.W w.U := (fun bad => d15 w x3 bad)
  let x8 : ¬ pos w.U w.E w.W := (fun bad => d37 w x7 bad)
  let x9 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x8)
  let x10 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x3 bad)
  let x11 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x10)
  let x12 : ¬ pos w.T w.h w.E := (fun bad => d198 w x2 x11 bad)
  let x13 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x12 x9)
  let x14 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d594 w bad x0 x1)
  d484 w x13 x11 x5 x6 x0 x4 x14 x1

lemma d598 (w : Witness) : pos w.O w.W w.T → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x3 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x4 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x1)
  let x5 : ¬ pos w.T w.W w.U := (fun bad => d15 w x4 bad)
  let x6 : ¬ pos w.U w.E w.W := (fun bad => d37 w x5 bad)
  let x7 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x6)
  let x8 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x4 bad)
  let x9 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x8)
  let x10 : ¬ pos w.T w.h w.E := (fun bad => d198 w x2 x9 bad)
  let x11 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x10 x7)
  let x12 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x1)
  let x13 : ¬ pos w.O w.W w.h := (fun bad => d465 w x12 bad x5 x11)
  let x14 : ¬ pos w.U w.h w.E := (fun bad => d48 w x10 bad)
  let x15 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x14)
  let x16 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x4 bad x11 x15)
  let x17 : ¬ pos w.O w.T w.W := (fun bad => d1 w bad x0)
  let x18 : pos w.O w.h w.T := Classical.byContradiction (fun bad => d233 w x0 x11 x13 bad)
  let x19 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d366 w x0 x16 bad x11 x13 x5)
  let x20 : ¬ pos w.O w.T w.h := (fun bad => d232 w bad x11 x13 x17)
  let x21 : ¬ pos w.O w.h w.U := (fun bad => d556 w bad x0 x18 x19)
  d212 w x3 x15 x21 x20

lemma d599 (w : Witness) : pos w.T w.U w.u → pos w.O w.u w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x5 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x6 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x7 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x8 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x9 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x10 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x11 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x12 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x3)
  let x13 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x3)
  let x14 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x13 x12 bad)
  let x15 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x14)
  let x16 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x12 bad)
  let x17 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x16)
  let x18 : ¬ pos w.T w.h w.E := (fun bad => d198 w x5 x17 bad)
  let x19 : ¬ pos w.U w.h w.E := (fun bad => d48 w x18 bad)
  let x20 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x19)
  let x21 : ¬ pos w.T w.W w.U := (fun bad => d15 w x12 bad)
  let x22 : ¬ pos w.U w.E w.W := (fun bad => d37 w x21 bad)
  let x23 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x22)
  let x24 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x18 x23)
  let x25 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x3)
  let x26 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x12 x11 x24 x25 x20)
  let x27 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x4 x20 bad x26)
  let x28 : ¬ pos w.O w.W w.U := (fun bad => d188 w x15 bad x27)
  let x29 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x28)
  let x30 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x25)
  let x31 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x21)
  let x32 : ¬ pos w.u w.W w.e := (fun bad => d69 w x3 bad)
  let x33 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x32)
  let x34 : ¬ pos w.T w.u w.U := (fun bad => d13 w x0 bad)
  let x35 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d400 w x6 x0 x11 x10 bad)
  let x36 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d292 w x9 x12 x25 x34 x11 bad)
  let x37 : ¬ pos w.T w.U w.e := (fun bad => d14 w bad x35)
  let x38 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x36 bad)
  let x39 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x38)
  let x40 : ¬ pos w.T w.e w.H := (fun bad => d180 w x7 x39 bad)
  let x41 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x40 x3)
  let x42 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x39 x41 x33 x40)
  let x43 : ¬ pos w.T w.U w.H := (fun bad => d353 w bad x39 x37 x41 x21 x40)
  let x44 : ¬ pos w.O w.H w.T := (fun bad => d340 w bad x39 x8 x41 x2 x40)
  let x45 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d251 w x36 bad x41 x42)
  let x46 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d217 w x9 x42 bad x44)
  let x47 : ¬ meet w.O w.u w.W w.H := (fun bad => d171 w bad x1 x46)
  let x48 : meet w.u w.T w.W w.H := Classical.byContradiction (fun bad => d179 w x47 bad)
  let x49 : ¬ pos w.T w.H w.W := (fun bad => d176 w x48 x45 bad)
  let x50 : ¬ pos w.O w.H w.W := (fun bad => d228 w bad x49 x44 x2)
  let x51 : ¬ pos w.O w.T w.H := (fun bad => d324 w bad x36 x10 x49 x25 x42)
  let x52 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x50)
  let x53 : ¬ pos w.O w.W w.H := (fun bad => d229 w bad x41 x51 x25)
  let x54 : ¬ pos w.O w.U w.H := (fun bad => d210 w bad x43 x51 x11)
  let x55 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x53)
  let x56 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x54)
  d102 w x56 x29 x55 x52 x30 x31

lemma d600 (w : Witness) : pos w.O w.u w.W → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x5 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x6 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x7 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x8 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x9 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x10 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x11 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x2)
  let x12 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x2)
  let x13 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x12 x11 bad)
  let x14 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x13)
  let x15 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x11 bad)
  let x16 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x15)
  let x17 : ¬ pos w.T w.h w.E := (fun bad => d198 w x3 x16 bad)
  let x18 : ¬ pos w.U w.h w.E := (fun bad => d48 w x17 bad)
  let x19 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x18)
  let x20 : ¬ pos w.T w.W w.U := (fun bad => d15 w x11 bad)
  let x21 : ¬ pos w.U w.E w.W := (fun bad => d37 w x20 bad)
  let x22 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x21)
  let x23 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x17 x22)
  let x24 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x2)
  let x25 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x11 x10 x23 x24 x19)
  let x26 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x4 x19 bad x25)
  let x27 : ¬ pos w.O w.W w.U := (fun bad => d188 w x14 bad x26)
  let x28 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x27)
  let x29 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x24)
  let x30 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x20)
  let x31 : ¬ pos w.u w.W w.e := (fun bad => d69 w x2 bad)
  let x32 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x31)
  let x33 : ¬ pos w.T w.U w.u := (fun bad => d599 w bad x0 x1 x2)
  let x34 : ¬ pos w.T w.u w.E := (fun bad => d398 w x4 bad x8 x5 x33)
  let x35 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d317 w x9 x16 x5 bad x1 x34)
  let x36 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x35 bad)
  let x37 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x36)
  let x38 : ¬ pos w.T w.e w.H := (fun bad => d180 w x6 x37 bad)
  let x39 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x38 x2)
  let x40 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x37 x39 x32 x38)
  let x41 : ¬ pos w.O w.H w.T := (fun bad => d340 w bad x37 x7 x39 x1 x38)
  let x42 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d251 w x35 bad x39 x40)
  let x43 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d217 w x9 x40 bad x41)
  let x44 : ¬ meet w.O w.u w.W w.H := (fun bad => d171 w bad x0 x43)
  let x45 : meet w.u w.T w.W w.H := Classical.byContradiction (fun bad => d179 w x44 bad)
  let x46 : ¬ pos w.T w.H w.W := (fun bad => d176 w x45 x42 bad)
  let x47 : ¬ pos w.O w.H w.W := (fun bad => d228 w bad x46 x41 x1)
  let x48 : ¬ pos w.O w.T w.H := (fun bad => d324 w bad x35 x8 x46 x24 x40)
  let x49 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x47)
  let x50 : ¬ pos w.O w.W w.H := (fun bad => d229 w bad x39 x48 x24)
  let x51 : ¬ pos w.T w.U w.H := (fun bad => d299 w x9 bad x48 x33 x10 x40)
  let x52 : ¬ pos w.O w.U w.H := (fun bad => d210 w bad x51 x48 x10)
  let x53 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x50)
  let x54 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x52)
  d102 w x54 x28 x53 x49 x29 x30

lemma d601 (w : Witness) : pos w.O w.H w.W → ¬ pos w.O w.H w.T → ¬ pos w.T w.H w.u → pos w.T w.W w.u → ¬ pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 x4 =>
  let x5 : ¬ pos w.T w.H w.W := (fun bad => d546 w bad x2 x3 x0)
  d228 w x0 x5 x1 x4

lemma d602 (w : Witness) : ¬ pos w.O w.T w.H → ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x6 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x7 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x8 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x9 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x10 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x11 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x2)
  let x12 : ¬ pos w.O w.u w.W := (fun bad => d600 w bad x1 x2)
  let x13 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d214 w x7 bad x12 x11)
  let x14 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x13 bad)
  let x15 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x14)
  let x16 : ¬ pos w.u w.W w.e := (fun bad => d69 w x2 bad)
  let x17 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x16)
  let x18 : ¬ pos w.T w.e w.H := (fun bad => d180 w x6 x15 bad)
  let x19 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x18 x2)
  let x20 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x15 x19 x17 x18)
  let x21 : ¬ pos w.O w.H w.T := (fun bad => d340 w bad x15 x5 x19 x1 x18)
  let x22 : ¬ pos w.O w.H w.W := (fun bad => d601 w bad x21 x20 x13 x1)
  let x23 : ¬ wall w.H w.W w.O w.U := (fun bad => d96 w bad x22)
  let x24 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x2)
  let x25 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x2)
  let x26 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x25 x24 bad)
  let x27 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x26)
  let x28 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x24 bad)
  let x29 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x28)
  let x30 : ¬ pos w.T w.h w.E := (fun bad => d198 w x4 x29 bad)
  let x31 : ¬ pos w.U w.h w.E := (fun bad => d48 w x30 bad)
  let x32 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x31)
  let x33 : ¬ pos w.T w.W w.U := (fun bad => d15 w x24 bad)
  let x34 : ¬ pos w.U w.E w.W := (fun bad => d37 w x33 bad)
  let x35 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x34)
  let x36 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x30 x35)
  let x37 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x24 x10 x36 x11 x32)
  let x38 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x3 x32 bad x37)
  let x39 : ¬ pos w.O w.W w.U := (fun bad => d188 w x27 bad x38)
  let x40 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x39)
  let x41 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x11)
  let x42 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x33)
  let x43 : ¬ pos w.O w.W w.H := (fun bad => d229 w bad x19 x0 x11)
  let x44 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x43)
  let x45 : wall w.O w.U w.W w.H := Classical.byContradiction (fun bad => d102 w bad x40 x44 x23 x41 x42)
  let x46 : pos w.O w.U w.H := Classical.byContradiction (fun bad => d91 w x45 bad)
  let x47 : pos w.T w.U w.H := Classical.byContradiction (fun bad => d210 w x46 bad x0 x10)
  let x48 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d299 w x7 x47 x0 bad x10 x20)
  let x49 : pos w.T w.U w.e := Classical.byContradiction (fun bad => d353 w x47 x15 bad x19 x33 x18)
  let x50 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d400 w x8 x48 x10 x9 bad)
  d14 w x49 x50

lemma d603 (w : Witness) : ¬ pos w.O w.T w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 =>
  let x2 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x3 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x6 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x7 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x8 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x1)
  let x9 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x1)
  let x10 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x9 x8 bad)
  let x11 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x10)
  let x12 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x8 bad)
  let x13 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x12)
  let x14 : ¬ pos w.T w.h w.E := (fun bad => d198 w x4 x13 bad)
  let x15 : ¬ pos w.U w.h w.E := (fun bad => d48 w x14 bad)
  let x16 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x15)
  let x17 : ¬ pos w.T w.W w.U := (fun bad => d15 w x8 bad)
  let x18 : ¬ pos w.U w.E w.W := (fun bad => d37 w x17 bad)
  let x19 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x18)
  let x20 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x14 x19)
  let x21 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x1)
  let x22 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x8 x2 x20 x21 x16)
  let x23 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x3 x16 bad x22)
  let x24 : ¬ pos w.O w.W w.U := (fun bad => d188 w x11 bad x23)
  let x25 : ¬ block w.U w.O w.u w.W w.h := (fun bad => d135 w bad x24)
  let x26 : ¬ block w.T w.W w.h w.O w.u := (fun bad => d134 w bad x22)
  let x27 : ¬ block w.U w.W w.h w.O w.u := (fun bad => d412 w bad x11)
  let x28 : ¬ pos w.O w.W w.h := (fun bad => d465 w x9 bad x17 x20)
  let x29 : ¬ wall w.W w.h w.O w.u := (fun bad => d127 w bad x28)
  let x30 : ¬ pos w.u w.W w.e := (fun bad => d69 w x1 bad)
  let x31 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x30)
  let x32 : ¬ block w.T w.O w.u w.W w.h := (fun bad => d132 w bad x31)
  let x33 : ¬ pos w.O w.u w.W := (fun bad => d600 w bad x0 x1)
  let x34 : ¬ wall w.O w.u w.W w.h := (fun bad => d123 w bad x33)
  let x35 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d214 w x5 bad x33 x21)
  let x36 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d62 w x35 bad)
  let x37 : pos w.T w.e w.W := Classical.byContradiction (fun bad => d67 w bad x36)
  let x38 : ¬ pos w.T w.e w.H := (fun bad => d180 w x6 x37 bad)
  let x39 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x38 x1)
  let x40 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x37 x39 x31 x38)
  let x41 : ¬ pos w.u w.W w.H := (fun bad => d250 w bad x39 x40 x31)
  let x42 : pos w.u w.H w.W := Classical.byContradiction (fun bad => d251 w x35 bad x39 x40)
  let x43 : pos w.O w.T w.H := Classical.byContradiction (fun bad => d602 w bad x0 x1)
  let x44 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d324 w x43 x35 x7 bad x21 x40)
  let x45 : ¬ pos w.O w.W w.u := (fun bad => d480 w x44 x42 x41 bad x21 x31)
  let x46 : ¬ wall w.u w.O w.W w.h := (fun bad => d125 w bad x45)
  let x47 : wall w.h w.W w.O w.u := Classical.byContradiction (fun bad => d141 w x34 x46 x29 bad x32 x26 x25 x27)
  let x48 : pos w.O w.h w.W := Classical.byContradiction (fun bad => d129 w x47 bad)
  let x49 : pos w.u w.h w.W := Classical.byContradiction (fun bad => d130 w x47 bad)
  let x50 : pos w.u w.W w.h := Classical.byContradiction (fun bad => d374 w x48 x35 x0 bad x33 x20)
  d29 w x50 x49

lemma d604 (w : Witness) : ¬ pos w.O w.H w.W → pos w.T w.e w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x4 : ¬ pos w.T w.e w.H := (fun bad => d180 w x3 x1 bad)
  let x5 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x4 x2)
  let x6 : ¬ pos w.u w.W w.e := (fun bad => d69 w x2 bad)
  let x7 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x6)
  let x8 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x1 x5 x7 x4)
  let x9 : ¬ pos w.u w.W w.H := (fun bad => d250 w bad x5 x8 x7)
  let x10 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x1 bad)
  let x11 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d63 w bad x10)
  let x12 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d603 w bad x2)
  let x13 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d570 w x5 x0 bad x11 x12 x7)
  let x14 : pos w.O w.T w.H := Classical.byContradiction (fun bad => d230 w x12 x5 x0 bad)
  let x15 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d236 w x13 x9 x0 bad)
  d573 w x14 x13 x15 x12

lemma d605 (w : Witness) : pos w.T w.e w.W → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 =>
  let x2 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  let x5 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d603 w bad x1)
  let x8 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x1)
  let x9 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x1)
  let x10 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x9 x8 bad)
  let x11 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x10)
  let x12 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x8 bad)
  let x13 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x12)
  let x14 : ¬ pos w.T w.h w.E := (fun bad => d198 w x3 x13 bad)
  let x15 : ¬ pos w.U w.h w.E := (fun bad => d48 w x14 bad)
  let x16 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x15)
  let x17 : ¬ pos w.T w.W w.U := (fun bad => d15 w x8 bad)
  let x18 : ¬ pos w.U w.E w.W := (fun bad => d37 w x17 bad)
  let x19 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x18)
  let x20 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x14 x19)
  let x21 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x1)
  let x22 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x8 x6 x20 x21 x16)
  let x23 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x2 x16 bad x22)
  let x24 : ¬ pos w.O w.W w.U := (fun bad => d188 w x11 bad x23)
  let x25 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x24)
  let x26 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x21)
  let x27 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x17)
  let x28 : ¬ pos w.u w.W w.e := (fun bad => d69 w x1 bad)
  let x29 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x28)
  let x30 : pos w.u w.e w.W := Classical.byContradiction (fun bad => d66 w x0 bad)
  let x31 : ¬ pos w.T w.e w.H := (fun bad => d180 w x4 x0 bad)
  let x32 : pos w.T w.W w.u := Classical.byContradiction (fun bad => d63 w bad x30)
  let x33 : ¬ pos w.T w.W w.H := (fun bad => d571 w bad x31 x1)
  let x34 : ¬ pos w.T w.H w.u := (fun bad => d409 w bad x0 x33 x29 x31)
  let x35 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d604 w bad x0 x1)
  let x36 : ¬ pos w.O w.W w.H := (fun bad => d11 w bad x35)
  let x37 : ¬ pos w.T w.H w.W := (fun bad => d546 w bad x34 x32 x35)
  let x38 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x36)
  let x39 : ¬ pos w.O w.T w.H := (fun bad => d324 w bad x32 x5 x37 x21 x34)
  let x40 : ¬ pos w.U w.H w.W := (fun bad => d364 w x7 bad x24 x37 x36 x17)
  let x41 : ¬ pos w.O w.U w.H := (fun bad => d272 w x7 bad x39 x24 x6 x36)
  let x42 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x40)
  let x43 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x41)
  d102 w x43 x25 x38 x42 x26 x27

lemma d606 (w : Witness) : ¬ pos w.O w.T w.H → ¬ pos w.T w.H w.W → ¬ pos w.T w.W w.H → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x5 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d603 w bad x3)
  let x8 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x3)
  let x9 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x3)
  let x10 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x9 x8 bad)
  let x11 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x10)
  let x12 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x8 bad)
  let x13 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x12)
  let x14 : ¬ pos w.T w.h w.E := (fun bad => d198 w x5 x13 bad)
  let x15 : ¬ pos w.U w.h w.E := (fun bad => d48 w x14 bad)
  let x16 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x15)
  let x17 : ¬ pos w.T w.W w.U := (fun bad => d15 w x8 bad)
  let x18 : ¬ pos w.U w.E w.W := (fun bad => d37 w x17 bad)
  let x19 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x18)
  let x20 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x14 x19)
  let x21 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x3)
  let x22 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x8 x6 x20 x21 x16)
  let x23 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x4 x16 bad x22)
  let x24 : ¬ pos w.O w.W w.U := (fun bad => d188 w x11 bad x23)
  let x25 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x24)
  let x26 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x21)
  let x27 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x17)
  let x28 : ¬ pos w.O w.W w.H := (fun bad => d229 w bad x2 x0 x21)
  let x29 : ¬ pos w.O w.U w.H := (fun bad => d272 w x7 bad x0 x24 x6 x28)
  let x30 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x28)
  let x31 : ¬ pos w.U w.H w.W := (fun bad => d364 w x7 bad x24 x1 x28 x17)
  let x32 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x29)
  let x33 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x31)
  d102 w x32 x25 x30 x33 x26 x27

lemma d607 (w : Witness) : pos w.O w.T w.H → ¬ pos w.T w.W w.H → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x4 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x5 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x2)
  let x6 : ¬ pos w.T w.e w.W := (fun bad => d605 w bad x2)
  let x7 : ¬ pos w.u w.e w.W := (fun bad => d67 w x6 bad)
  let x8 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x7)
  let x9 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d214 w x4 x8 bad x5)
  let x10 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d603 w bad x2)
  let x11 : ¬ pos w.O w.H w.T := (fun bad => d2 w x0 bad)
  let x12 : ¬ pos w.O w.u w.H := (fun bad => d573 w x0 x9 bad x10)
  let x13 : ¬ pos w.T w.H w.u := (fun bad => d323 w x10 bad x11 x8 x3 x1)
  d217 w x4 x13 x12 x11

lemma d608 (w : Witness) : ¬ pos w.T w.W w.H → ¬ pos w.T w.W w.e → False :=
  fun x0 x1 =>
  let x2 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x5 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x1)
  let x8 : ¬ pos w.T w.W w.U := (fun bad => d15 w x7 bad)
  let x9 : ¬ pos w.u w.W w.e := (fun bad => d69 w x1 bad)
  let x10 : ¬ pos w.T w.u w.W := (fun bad => d64 w bad x9)
  let x11 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d603 w bad x1)
  let x12 : ¬ pos w.T w.e w.W := (fun bad => d605 w bad x1)
  let x13 : ¬ pos w.u w.e w.W := (fun bad => d67 w x12 bad)
  let x14 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x13)
  let x15 : ¬ pos w.T w.U w.u := (fun bad => d298 w x11 bad x6 x14 x5 x8)
  let x16 : ¬ pos w.U w.u w.W := (fun bad => d237 w bad x10 x8 x15)
  let x17 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x1)
  let x18 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d214 w x4 x14 bad x17)
  let x19 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x1)
  let x20 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x19 x7 bad)
  let x21 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x20)
  let x22 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x7 bad)
  let x23 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x22)
  let x24 : ¬ pos w.T w.h w.E := (fun bad => d198 w x3 x23 bad)
  let x25 : ¬ pos w.U w.h w.E := (fun bad => d48 w x24 bad)
  let x26 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x25)
  let x27 : ¬ pos w.U w.E w.W := (fun bad => d37 w x8 bad)
  let x28 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x27)
  let x29 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x24 x28)
  let x30 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x7 x6 x29 x17 x26)
  let x31 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x2 x26 bad x30)
  let x32 : ¬ pos w.O w.W w.U := (fun bad => d188 w x21 bad x31)
  let x33 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x32)
  let x34 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x17)
  let x35 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x8)
  let x36 : ¬ pos w.O w.T w.H := (fun bad => d607 w bad x0 x1)
  let x37 : pos w.O w.H w.W := Classical.byContradiction (fun bad => d230 w x11 x0 bad x36)
  let x38 : ¬ pos w.O w.W w.H := (fun bad => d229 w bad x0 x36 x17)
  let x39 : ¬ pos w.O w.U w.H := (fun bad => d272 w x11 bad x36 x32 x6 x38)
  let x40 : pos w.T w.H w.W := Classical.byContradiction (fun bad => d606 w x36 bad x0 x1)
  let x41 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x38)
  let x42 : ¬ wall w.O w.U w.W w.H := (fun bad => d91 w bad x39)
  let x43 : ¬ pos w.u w.H w.W := (fun bad => d503 w bad x40 x37)
  let x44 : wall w.H w.W w.O w.U := Classical.byContradiction (fun bad => d102 w x42 x33 x41 bad x34 x35)
  let x45 : ¬ pos w.U w.H w.W := (fun bad => d381 w x18 bad x38 x16 x32 x43)
  d97 w x44 x45

lemma d609 (w : Witness) : ¬ pos w.T w.W w.e → False :=
  fun x0 =>
  let x1 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x2 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x3 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x4 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x5 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x6 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d592 w bad x0)
  let x7 : ¬ pos w.T w.W w.U := (fun bad => d15 w x6 bad)
  let x8 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x6 bad)
  let x9 : ¬ pos w.U w.E w.W := (fun bad => d37 w x7 bad)
  let x10 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x8)
  let x11 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x9)
  let x12 : ¬ pos w.T w.h w.E := (fun bad => d198 w x1 x10 bad)
  let x13 : ¬ pos w.U w.h w.E := (fun bad => d48 w x12 bad)
  let x14 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x12 x11)
  let x15 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x13)
  let x16 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d597 w bad x0)
  let x17 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x16 x6 bad)
  let x18 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x17)
  let x19 : ¬ pos w.O w.W w.T := (fun bad => d598 w bad x0)
  let x20 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x19)
  let x21 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x6 x4 x14 x19 x15)
  let x22 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x2 x15 bad x21)
  let x23 : ¬ pos w.O w.W w.U := (fun bad => d188 w x18 bad x22)
  let x24 : pos w.O w.T w.W := Classical.byContradiction (fun bad => d603 w bad x0)
  let x25 : ¬ pos w.T w.e w.W := (fun bad => d605 w bad x0)
  let x26 : ¬ pos w.u w.e w.W := (fun bad => d67 w x25 bad)
  let x27 : ¬ pos w.T w.W w.u := (fun bad => d62 w bad x26)
  let x28 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d214 w x3 x27 bad x19)
  let x29 : ¬ pos w.T w.U w.u := (fun bad => d298 w x24 bad x4 x27 x5 x7)
  let x30 : ¬ pos w.O w.U w.u := (fun bad => d204 w bad x29 x5 x4)
  let x31 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d608 w bad x0)
  let x32 : ¬ pos w.T w.H w.W := (fun bad => d19 w x31 bad)
  let x33 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d571 w x31 bad x0)
  let x34 : ¬ meet w.u w.T w.W w.H := (fun bad => d576 w x31 bad x0)
  let x35 : pos w.u w.e w.H := Classical.byContradiction (fun bad => d73 w x33 bad)
  let x36 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x34)
  let x37 : pos w.T w.H w.u := Classical.byContradiction (fun bad => d71 w bad x35)
  let x38 : ¬ pos w.O w.u w.H := (fun bad => d171 w x36 x28 bad)
  let x39 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d253 w x37 bad x32 x27)
  let x40 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d427 w x23 bad x38 x30 x28 x24 x7 x32 x20)
  d173 w x36 x40 x39

lemma d610 (w : Witness) : pos w.T w.e w.W → False :=
  fun x0 =>
  let x1 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  d18 w x0 x1

lemma d611 (w : Witness) : ¬ pos w.u w.W w.e → False :=
  fun x0 =>
  let x1 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  d68 w x1 x0

lemma d612 (w : Witness) : pos w.T w.H w.e → False :=
  fun x0 =>
  let x1 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  let x2 : meet w.T w.e w.W w.H := Classical.byContradiction (fun bad => d186 w bad)
  d181 w x2 x1 x0

lemma d613 (w : Witness) : pos w.T w.H w.W → False :=
  fun x0 =>
  let x1 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  d434 w x0 x1

lemma d614 (w : Witness) : pos w.u w.e w.W → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.e w.W := (fun bad => d610 w bad)
  d67 w x1 x0

lemma d615 (w : Witness) : ¬ pos w.T w.u w.W → False :=
  fun x0 =>
  let x1 : pos w.u w.W w.e := Classical.byContradiction (fun bad => d611 w bad)
  d65 w x0 x1

lemma d616 (w : Witness) : pos w.u w.H w.e → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.H w.e := (fun bad => d612 w bad)
  d75 w x1 x0

lemma d617 (w : Witness) : pos w.T w.W w.u → False :=
  fun x0 =>
  let x1 : ¬ pos w.u w.e w.W := (fun bad => d614 w bad)
  d62 w x0 x1

lemma d618 (w : Witness) : pos w.T w.u w.H → False :=
  fun x0 =>
  let x1 : ¬ pos w.u w.H w.e := (fun bad => d616 w bad)
  d72 w x0 x1

lemma d619 (w : Witness) : pos w.u w.H w.W → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.u w.H := (fun bad => d618 w bad)
  let x2 : ¬ pos w.T w.H w.W := (fun bad => d613 w bad)
  let x3 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  d252 w x0 x2 x1 x3

lemma d620 (w : Witness) : ¬ pos w.u w.W w.H → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.u w.H := (fun bad => d618 w bad)
  let x2 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d615 w bad)
  let x3 : ¬ pos w.T w.H w.W := (fun bad => d613 w bad)
  d254 w x2 x0 x3 x1

lemma d621 (w : Witness) : pos w.T w.W w.U → ¬ block w.U w.W w.h w.u w.e → pos w.O w.T w.W → False :=
  fun x0 x1 x2 =>
  let x3 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x4 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x5 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  let x6 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d615 w bad)
  let x7 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x8 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x9 : ¬ pos w.O w.W w.T := (fun bad => d1 w x2 bad)
  let x10 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d569 w bad x9)
  let x11 : ¬ pos w.T w.U w.W := (fun bad => d15 w bad x0)
  let x12 : pos w.U w.E w.W := Classical.byContradiction (fun bad => d36 w x0 bad)
  let x13 : pos w.T w.E w.W := Classical.byContradiction (fun bad => d41 w bad x12)
  let x14 : ¬ pos w.T w.E w.h := (fun bad => d197 w x3 x13 bad)
  let x15 : ¬ pos w.T w.W w.h := (fun bad => d447 w bad x13)
  let x16 : ¬ pos w.T w.h w.U := (fun bad => d408 w bad x13 x15 x11 x14)
  let x17 : ¬ pos w.O w.T w.h := (fun bad => d334 w bad x13 x4 x15 x9 x14)
  let x18 : pos w.O w.h w.W := Classical.byContradiction (fun bad => d234 w x2 x15 bad x17)
  let x19 : pos w.U w.h w.W := Classical.byContradiction (fun bad => d247 w x0 bad x15 x16)
  let x20 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d568 w bad x17)
  let x21 : ¬ pos w.U w.W w.h := (fun bad => d26 w bad x19)
  let x22 : ¬ meet w.O w.U w.W w.h := (fun bad => d190 w bad x18 x19)
  let x23 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d196 w x22 bad)
  let x24 : ¬ pos w.T w.h w.W := (fun bad => d193 w x23 x19 bad)
  let x25 : pos w.T w.u w.h := Classical.byContradiction (fun bad => d526 w bad x24 x21 x1 x20 x10 x6 x5 x15)
  d329 w x2 x25 x17 x8 x7 x24

lemma d622 (w : Witness) : ¬ pos w.T w.h w.W → ¬ pos w.T w.U w.h → pos w.T w.U w.W → ¬ block w.U w.W w.h w.u w.e → pos w.O w.W w.U → pos w.O w.T w.W → False :=
  fun x0 x1 x2 x3 x4 x5 =>
  let x6 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x7 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x8 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x9 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x10 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  let x11 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d596 w bad x2)
  let x12 : ¬ pos w.T w.W w.U := (fun bad => d621 w bad x3 x5)
  let x13 : ¬ pos w.T w.U w.u := (fun bad => d298 w x5 bad x6 x9 x8 x12)
  let x14 : ¬ pos w.O w.W w.T := (fun bad => d1 w x5 bad)
  let x15 : ¬ block w.O w.W w.h w.u w.e := (fun bad => d569 w bad x14)
  let x16 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d249 w x2 bad x0 x1)
  let x17 : ¬ pos w.O w.T w.h := (fun bad => d315 w bad x2 x6 x0 x14 x1)
  let x18 : pos w.O w.h w.U := Classical.byContradiction (fun bad => d212 w x7 x1 bad x17)
  let x19 : ¬ pos w.U w.h w.W := (fun bad => d26 w x16 bad)
  let x20 : ¬ pos w.T w.u w.h := (fun bad => d329 w x5 bad x17 x9 x8 x0)
  let x21 : ¬ meet w.O w.U w.W w.h := (fun bad => d188 w bad x4 x18)
  let x22 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d440 w bad x19 x2 x13)
  let x23 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d196 w x21 bad)
  let x24 : pos w.T w.W w.h := Classical.byContradiction (fun bad => d438 w x20 x22 x15 bad x11 x0 x3 x10)
  d415 w x24 x2 x23

lemma d623 (w : Witness) : block w.U w.W w.h w.u w.e → False :=
  fun x0 =>
  let x1 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  let x2 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d446 w x0 bad x1)
  d593 w x0 x2

lemma d624 (w : Witness) : ¬ pos w.O w.W w.H → ¬ pos w.O w.W w.U → pos w.O w.T w.W → False :=
  fun x0 x1 x2 =>
  let x3 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x4 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d623 w bad)
  let x5 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x6 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x7 : ¬ pos w.T w.H w.W := (fun bad => d613 w bad)
  let x8 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x9 : ¬ wall w.U w.O w.W w.H := (fun bad => d92 w bad x1)
  let x10 : ¬ pos w.T w.W w.U := (fun bad => d621 w bad x4 x2)
  let x11 : ¬ pos w.T w.U w.u := (fun bad => d298 w x2 bad x8 x5 x6 x10)
  let x12 : ¬ pos w.O w.U w.u := (fun bad => d204 w bad x11 x6 x8)
  let x13 : ¬ block w.T w.W w.H w.O w.U := (fun bad => d101 w bad x10)
  let x14 : ¬ pos w.O w.W w.T := (fun bad => d1 w x2 bad)
  let x15 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d214 w x3 x5 bad x14)
  let x16 : ¬ block w.T w.O w.U w.W w.H := (fun bad => d98 w bad x14)
  let x17 : ¬ wall w.W w.H w.O w.U := (fun bad => d94 w bad x0)
  let x18 : pos w.O w.u w.H := Classical.byContradiction (fun bad => d427 w x1 x0 bad x12 x15 x2 x10 x7 x16)
  let x19 : ¬ pos w.U w.H w.W := (fun bad => d364 w x2 bad x1 x7 x0 x10)
  let x20 : ¬ pos w.O w.T w.H := (fun bad => d573 w bad x15 x18 x2)
  let x21 : ¬ wall w.H w.W w.O w.U := (fun bad => d97 w bad x19)
  let x22 : ¬ pos w.O w.U w.H := (fun bad => d272 w x2 bad x20 x1 x8 x0)
  let x23 : wall w.O w.U w.W w.H := Classical.byContradiction (fun bad => d102 w bad x9 x17 x21 x16 x13)
  d91 w x23 x22

lemma d625 (w : Witness) : pos w.O w.W w.H → pos w.O w.T w.W → False :=
  fun x0 x1 =>
  let x2 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d620 w bad)
  let x3 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x4 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x5 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x6 : ¬ pos w.O w.W w.T := (fun bad => d1 w x1 bad)
  let x7 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d214 w x5 x4 bad x6)
  let x8 : ¬ pos w.O w.H w.W := (fun bad => d11 w x0 bad)
  let x9 : ¬ meet w.O w.u w.W w.H := (fun bad => d173 w bad x0 x2)
  let x10 : meet w.u w.T w.W w.H := Classical.byContradiction (fun bad => d179 w x9 bad)
  let x11 : ¬ pos w.T w.W w.H := (fun bad => d175 w x10 x2 bad)
  let x12 : pos w.O w.T w.H := Classical.byContradiction (fun bad => d230 w x1 x11 x8 bad)
  let x13 : ¬ pos w.O w.H w.T := (fun bad => d2 w x12 bad)
  let x14 : ¬ pos w.O w.u w.H := (fun bad => d573 w x12 x7 bad x1)
  let x15 : ¬ pos w.T w.H w.u := (fun bad => d323 w x1 bad x13 x4 x3 x11)
  d217 w x5 x15 x14 x13

lemma d626 (w : Witness) : pos w.T w.W w.E → pos w.O w.T w.W → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x3 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d623 w bad)
  let x4 : ¬ pos w.O w.W w.H := (fun bad => d625 w bad x1)
  let x5 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d624 w x4 bad x1)
  let x6 : ¬ pos w.T w.W w.U := (fun bad => d621 w bad x3 x1)
  let x7 : ¬ pos w.U w.E w.W := (fun bad => d37 w x6 bad)
  let x8 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x7)
  let x9 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d42 w x0 bad)
  let x10 : ¬ pos w.T w.h w.E := (fun bad => d198 w x2 x0 bad)
  let x11 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d39 w bad x9)
  let x12 : ¬ pos w.U w.h w.E := (fun bad => d48 w x10 bad)
  let x13 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x10 x8)
  let x14 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x12)
  d622 w x13 x14 x11 x3 x5 x1

lemma d627 (w : Witness) : pos w.O w.T w.W → False :=
  fun x0 =>
  let x1 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d623 w bad)
  let x2 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x3 : ¬ pos w.O w.W w.T := (fun bad => d1 w x0 bad)
  let x4 : ¬ pos w.T w.W w.U := (fun bad => d621 w bad x1 x0)
  let x5 : ¬ pos w.O w.W w.H := (fun bad => d625 w bad x0)
  let x6 : pos w.O w.W w.U := Classical.byContradiction (fun bad => d624 w x5 bad x0)
  let x7 : ¬ pos w.T w.W w.E := (fun bad => d626 w bad x0)
  let x8 : ¬ pos w.U w.W w.E := (fun bad => d43 w x7 bad)
  let x9 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x7 x3 x2)
  d578 w x6 x5 x4 x9 x8

lemma d628 (w : Witness) : ¬ pos w.O w.W w.e → False :=
  fun x0 =>
  let x1 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x2 : ¬ pos w.T w.e w.W := (fun bad => d610 w bad)
  let x3 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  d225 w x3 x2 x0 x1

lemma d629 (w : Witness) : pos w.O w.e w.W → False :=
  fun x0 =>
  let x1 : pos w.O w.W w.e := Classical.byContradiction (fun bad => d628 w bad)
  d9 w x0 x1

lemma d630 (w : Witness) : block w.O w.u w.e w.W w.h → False :=
  fun x0 =>
  let x1 : ¬ pos w.O w.e w.W := (fun bad => d629 w bad)
  d152 w x0 x1

lemma d631 (w : Witness) : wall w.W w.H w.U w.E → ¬ pos w.O w.W w.E → ¬ pos w.T w.U w.W → pos w.O w.W w.U → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d620 w bad)
  let x5 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  let x6 : ¬ pos w.T w.H w.W := (fun bad => d613 w bad)
  let x7 : ¬ pos w.U w.W w.E := (fun bad => d39 w x2 bad)
  let x8 : pos w.U w.W w.H := Classical.byContradiction (fun bad => d107 w x0 bad)
  let x9 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d523 w x0 x1 x3 x7 bad)
  let x10 : ¬ meet w.O w.u w.W w.H := (fun bad => d173 w bad x9 x4)
  let x11 : meet w.u w.T w.W w.H := Classical.byContradiction (fun bad => d179 w x10 bad)
  let x12 : ¬ pos w.T w.W w.H := (fun bad => d175 w x11 x4 bad)
  let x13 : ¬ pos w.T w.H w.U := (fun bad => d498 w bad x5 x6 x2 x12)
  d245 w x8 x12 x13 x2

lemma d632 (w : Witness) : pos w.T w.W w.H → pos w.O w.u w.W → False :=
  fun x0 x1 =>
  let x2 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x3 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x4 : ¬ pos w.u w.H w.W := (fun bad => d619 w bad)
  let x5 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d620 w bad)
  let x6 : ¬ meet w.u w.T w.W w.H := (fun bad => d175 w bad x5 x0)
  let x7 : pos w.O w.W w.H := Classical.byContradiction (fun bad => d369 w x1 x0 bad x2 x3 x4)
  let x8 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x6)
  d173 w x8 x7 x5

lemma d633 (w : Witness) : ¬ pos w.O w.W w.T → ¬ pos w.T w.U w.W → pos w.O w.W w.U → False :=
  fun x0 x1 x2 =>
  let x3 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x4 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x5 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x6 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x7 : ¬ pos w.u w.H w.W := (fun bad => d619 w bad)
  let x8 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d615 w bad)
  let x9 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x10 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  let x11 : ¬ pos w.T w.H w.W := (fun bad => d613 w bad)
  let x12 : ¬ pos w.U w.W w.E := (fun bad => d39 w x1 bad)
  let x13 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x12)
  let x14 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d121 w bad x13)
  let x15 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x12)
  let x16 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d118 w bad x1)
  let x17 : ¬ pos w.O w.U w.W := (fun bad => d4 w bad x2)
  let x18 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x17)
  let x19 : pos w.O w.u w.W := Classical.byContradiction (fun bad => d214 w x3 x5 bad x0)
  let x20 : ¬ pos w.O w.W w.u := (fun bad => d213 w bad x5 x0 x4)
  let x21 : ¬ pos w.O w.W w.E := (fun bad => d219 w bad x13 x0 x6)
  let x22 : ¬ pos w.O w.H w.W := (fun bad => d371 w bad x8 x9 x7 x20 x11)
  let x23 : ¬ block w.O w.W w.H w.U w.E := (fun bad => d115 w bad x21)
  let x24 : ¬ wall w.W w.H w.U w.E := (fun bad => d631 w bad x21 x1 x2)
  let x25 : ¬ pos w.T w.W w.H := (fun bad => d632 w bad x19)
  let x26 : ¬ pos w.T w.H w.U := (fun bad => d498 w bad x10 x11 x1 x25)
  let x27 : ¬ pos w.U w.E w.H := (fun bad => d44 w x26 bad)
  let x28 : ¬ pos w.U w.W w.H := (fun bad => d245 w bad x25 x26 x1)
  let x29 : ¬ wall w.U w.E w.W w.H := (fun bad => d104 w bad x27)
  let x30 : ¬ pos w.E w.H w.W := (fun bad => d383 w x2 bad x21 x28 x22 x12)
  let x31 : wall w.H w.W w.U w.E := Classical.byContradiction (fun bad => d122 w x29 x15 x24 bad x18 x23 x16 x14)
  d110 w x31 x30

lemma d634 (w : Witness) : ¬ pos w.T w.W w.H → pos w.O w.W w.T → ¬ pos w.T w.U w.W → ¬ block w.O w.U w.E w.W w.H → False :=
  fun x0 x1 x2 x3 =>
  let x4 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  let x5 : ¬ pos w.O w.U w.E := (fun bad => d537 w bad)
  let x6 : ¬ pos w.O w.T w.E := (fun bad => d538 w bad)
  let x7 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x8 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x9 : ¬ pos w.T w.e w.W := (fun bad => d610 w bad)
  let x10 : ¬ pos w.O w.e w.T := (fun bad => d536 w bad)
  let x11 : ¬ pos w.T w.H w.W := (fun bad => d613 w bad)
  let x12 : ¬ pos w.U w.W w.E := (fun bad => d39 w x2 bad)
  let x13 : ¬ pos w.T w.W w.E := (fun bad => d42 w bad x12)
  let x14 : ¬ block w.T w.W w.H w.U w.E := (fun bad => d121 w bad x13)
  let x15 : ¬ wall w.E w.U w.W w.H := (fun bad => d105 w bad x12)
  let x16 : ¬ block w.T w.U w.E w.W w.H := (fun bad => d118 w bad x2)
  let x17 : ¬ pos w.T w.H w.U := (fun bad => d498 w bad x4 x11 x2 x0)
  let x18 : ¬ pos w.U w.E w.H := (fun bad => d44 w x17 bad)
  let x19 : ¬ pos w.U w.W w.H := (fun bad => d245 w bad x0 x17 x2)
  let x20 : ¬ pos w.T w.E w.H := (fun bad => d46 w bad x18)
  let x21 : ¬ wall w.U w.E w.W w.H := (fun bad => d104 w bad x18)
  let x22 : ¬ wall w.W w.H w.U w.E := (fun bad => d107 w bad x19)
  let x23 : ¬ pos w.E w.H w.W := (fun bad => d258 w bad x11 x20 x13)
  let x24 : ¬ wall w.H w.W w.U w.E := (fun bad => d110 w bad x23)
  let x25 : block w.O w.W w.H w.U w.E := Classical.byContradiction (fun bad => d122 w x21 x15 x22 x24 x3 bad x16 x14)
  let x26 : pos w.O w.H w.U := Classical.byContradiction (fun bad => d116 w x25 bad)
  let x27 : pos w.O w.H w.E := Classical.byContradiction (fun bad => d117 w x25 bad)
  let x28 : ¬ pos w.O w.U w.H := (fun bad => d5 w bad x26)
  let x29 : pos w.O w.H w.T := Classical.byContradiction (fun bad => d270 w x7 x27 x6 x28 bad x5)
  let x30 : ¬ pos w.O w.T w.H := (fun bad => d2 w bad x29)
  let x31 : pos w.T w.e w.H := Classical.byContradiction (fun bad => d552 w bad x29 x0 x1 x8)
  d335 w x1 x31 x30 x9 x10 x11

lemma d635 (w : Witness) : pos w.O w.W w.T → ¬ pos w.T w.U w.W → ¬ block w.O w.U w.E w.W w.H → False :=
  fun x0 x1 x2 =>
  let x3 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x4 : ¬ pos w.T w.H w.W := (fun bad => d613 w bad)
  let x5 : pos w.u w.W w.H := Classical.byContradiction (fun bad => d620 w bad)
  let x6 : ¬ pos w.u w.H w.W := (fun bad => d619 w bad)
  let x7 : pos w.T w.W w.H := Classical.byContradiction (fun bad => d634 w bad x0 x1 x2)
  let x8 : ¬ meet w.u w.T w.W w.H := (fun bad => d175 w bad x5 x7)
  let x9 : meet w.O w.u w.W w.H := Classical.byContradiction (fun bad => d179 w bad x8)
  let x10 : ¬ pos w.O w.W w.H := (fun bad => d173 w x9 bad x5)
  let x11 : ¬ pos w.O w.W w.u := (fun bad => d509 w bad x10 x9 x6)
  d368 w x0 x5 x11 x4 x10 x3

lemma d636 (w : Witness) : ¬ pos w.T w.U w.W → pos w.O w.W w.U → False :=
  fun x0 x1 =>
  let x2 : ¬ pos w.O w.U w.W := (fun bad => d4 w bad x1)
  let x3 : ¬ block w.O w.U w.E w.W w.H := (fun bad => d111 w bad x2)
  let x4 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d633 w bad x0 x1)
  d635 w x4 x0 x3

lemma d637 (w : Witness) : pos w.T w.W w.h → pos w.O w.W w.U → False :=
  fun x0 x1 =>
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x3 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x4 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x5 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d636 w bad x1)
  let x6 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x5 bad)
  let x7 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x6)
  let x8 : ¬ pos w.T w.h w.E := (fun bad => d198 w x2 x7 bad)
  let x9 : ¬ pos w.U w.h w.E := (fun bad => d48 w x8 bad)
  let x10 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x9)
  let x11 : ¬ pos w.T w.W w.U := (fun bad => d15 w x5 bad)
  let x12 : ¬ pos w.U w.E w.W := (fun bad => d37 w x11 bad)
  let x13 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x12)
  let x14 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x8 x13)
  let x15 : ¬ meet w.U w.T w.W w.h := (fun bad => d415 w x0 x5 bad)
  let x16 : ¬ pos w.O w.W w.h := (fun bad => d465 w x0 bad x11 x14)
  let x17 : meet w.O w.U w.W w.h := Classical.byContradiction (fun bad => d196 w bad x15)
  let x18 : ¬ pos w.O w.T w.h := (fun bad => d232 w bad x14 x16 x3)
  let x19 : ¬ pos w.O w.h w.U := (fun bad => d188 w x17 x1 bad)
  d212 w x4 x10 x19 x18

lemma d638 (w : Witness) : pos w.O w.W w.U → False :=
  fun x0 =>
  let x1 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  let x2 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d615 w bad)
  let x3 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  let x4 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  let x5 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x6 : ¬ pos w.T w.e w.W := (fun bad => d610 w bad)
  let x7 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x8 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  let x9 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x10 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d630 w bad)
  let x11 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d623 w bad)
  let x12 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x13 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x14 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d636 w bad x0)
  let x15 : ¬ pos w.T w.W w.U := (fun bad => d15 w x14 bad)
  let x16 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d38 w x14 bad)
  let x17 : ¬ pos w.U w.E w.W := (fun bad => d37 w x15 bad)
  let x18 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d290 w x1 x2 x13 x15 x12 bad)
  let x19 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d43 w bad x16)
  let x20 : ¬ pos w.T w.E w.W := (fun bad => d40 w bad x17)
  let x21 : ¬ pos w.T w.u w.U := (fun bad => d13 w x18 bad)
  let x22 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d400 w x3 x18 x7 x13 bad)
  let x23 : ¬ pos w.T w.h w.E := (fun bad => d198 w x4 x19 bad)
  let x24 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d292 w x5 x14 bad x21 x7 x9)
  let x25 : ¬ pos w.T w.U w.e := (fun bad => d14 w bad x22)
  let x26 : ¬ pos w.U w.h w.E := (fun bad => d48 w x23 bad)
  let x27 : ¬ pos w.T w.h w.W := (fun bad => d437 w bad x23 x20)
  let x28 : ¬ pos w.U w.e w.W := (fun bad => d242 w bad x6 x15 x25)
  let x29 : ¬ pos w.T w.U w.h := (fun bad => d47 w bad x26)
  let x30 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d164 w bad x28)
  let x31 : ¬ pos w.T w.W w.h := (fun bad => d637 w bad x0)
  let x32 : ¬ pos w.O w.h w.T := (fun bad => d313 w bad x14 x7 x31 x12 x29)
  let x33 : block w.O w.W w.h w.u w.e := Classical.byContradiction (fun bad => d508 w x31 x10 bad x11 x27 x14 x30 x21 x9 x8)
  let x34 : ¬ pos w.O w.h w.W := (fun bad => d231 w bad x27 x32 x12)
  let x35 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d154 w x33 bad)
  let x36 : pos w.O w.h w.u := Classical.byContradiction (fun bad => d156 w x33 bad)
  let x37 : ¬ pos w.O w.u w.W := (fun bad => d7 w bad x35)
  d280 w x24 x36 x32 x37 x13 x34

lemma d639 (w : Witness) : ¬ pos w.T w.U w.W → False :=
  fun x0 =>
  let x1 : ¬ pos w.O w.W w.U := (fun bad => d638 w bad)
  let x2 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x3 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  d208 w x3 x0 x1 x2

lemma d640 (w : Witness) : pos w.T w.W w.U → False :=
  fun x0 =>
  let x1 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d639 w bad)
  d15 w x1 x0

lemma d641 (w : Witness) : ¬ pos w.U w.W w.E → False :=
  fun x0 =>
  let x1 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d639 w bad)
  d38 w x1 x0

lemma d642 (w : Witness) : pos w.U w.E w.W → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.W w.U := (fun bad => d640 w bad)
  d37 w x1 x0

lemma d643 (w : Witness) : ¬ pos w.T w.U w.u → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.W w.U := (fun bad => d640 w bad)
  let x2 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x3 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x4 : pos w.T w.u w.W := Classical.byContradiction (fun bad => d615 w bad)
  let x5 : pos w.O w.T w.U := Classical.byContradiction (fun bad => d533 w bad)
  d290 w x5 x4 x3 x1 x2 x0

lemma d644 (w : Witness) : ¬ pos w.T w.W w.E → False :=
  fun x0 =>
  let x1 : pos w.U w.W w.E := Classical.byContradiction (fun bad => d641 w bad)
  d43 w x0 x1

lemma d645 (w : Witness) : pos w.T w.E w.W → False :=
  fun x0 =>
  let x1 : ¬ pos w.U w.E w.W := (fun bad => d642 w bad)
  d40 w x0 x1

lemma d646 (w : Witness) : pos w.T w.u w.U → False :=
  fun x0 =>
  let x1 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d643 w bad)
  d13 w x1 x0

lemma d647 (w : Witness) : ¬ pos w.T w.e w.U → False :=
  fun x0 =>
  let x1 : pos w.T w.U w.u := Classical.byContradiction (fun bad => d643 w bad)
  let x2 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  let x3 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x4 : pos w.O w.T w.e := Classical.byContradiction (fun bad => d528 w bad)
  d400 w x4 x1 x2 x3 x0

lemma d648 (w : Witness) : pos w.T w.h w.E → False :=
  fun x0 =>
  let x1 : pos w.T w.W w.E := Classical.byContradiction (fun bad => d644 w bad)
  let x2 : meet w.T w.E w.W w.h := Classical.byContradiction (fun bad => d202 w bad)
  d198 w x2 x1 x0

lemma d649 (w : Witness) : ¬ pos w.O w.W w.T → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.u w.U := (fun bad => d646 w bad)
  let x2 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x3 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d639 w bad)
  let x4 : pos w.O w.u w.T := Classical.byContradiction (fun bad => d531 w bad)
  let x5 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  d292 w x4 x3 x0 x1 x5 x2

lemma d650 (w : Witness) : pos w.T w.U w.e → False :=
  fun x0 =>
  let x1 : pos w.T w.e w.U := Classical.byContradiction (fun bad => d647 w bad)
  d14 w x0 x1

lemma d651 (w : Witness) : pos w.U w.h w.E → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.h w.E := (fun bad => d648 w bad)
  d48 w x1 x0

lemma d652 (w : Witness) : pos w.T w.h w.W → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.h w.E := (fun bad => d648 w bad)
  let x2 : ¬ pos w.T w.E w.W := (fun bad => d645 w bad)
  d437 w x0 x1 x2

lemma d653 (w : Witness) : meet w.O w.U w.W w.h → False :=
  fun x0 =>
  let x1 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d649 w bad)
  let x2 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d639 w bad)
  let x3 : ¬ pos w.O w.W w.U := (fun bad => d638 w bad)
  let x4 : ¬ pos w.T w.W w.U := (fun bad => d640 w bad)
  let x5 : ¬ pos w.T w.h w.W := (fun bad => d652 w bad)
  d436 w x5 x0 x3 x2 x4 x1

lemma d654 (w : Witness) : pos w.U w.e w.W → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.U w.e := (fun bad => d650 w bad)
  let x2 : ¬ pos w.T w.W w.U := (fun bad => d640 w bad)
  let x3 : ¬ pos w.T w.e w.W := (fun bad => d610 w bad)
  d242 w x0 x3 x2 x1

lemma d655 (w : Witness) : pos w.T w.U w.h → False :=
  fun x0 =>
  let x1 : ¬ pos w.U w.h w.E := (fun bad => d651 w bad)
  d47 w x0 x1

lemma d656 (w : Witness) : ¬ meet w.U w.T w.W w.h → False :=
  fun x0 =>
  let x1 : ¬ meet w.O w.U w.W w.h := (fun bad => d653 w bad)
  d196 w x1 x0

lemma d657 (w : Witness) : block w.U w.u w.e w.W w.h → False :=
  fun x0 =>
  let x1 : ¬ pos w.U w.e w.W := (fun bad => d654 w bad)
  d164 w x0 x1

lemma d658 (w : Witness) : ¬ pos w.U w.W w.h → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.U w.h := (fun bad => d655 w bad)
  let x2 : ¬ pos w.T w.h w.W := (fun bad => d652 w bad)
  let x3 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d639 w bad)
  d249 w x3 x0 x2 x1

lemma d659 (w : Witness) : pos w.T w.W w.h → False :=
  fun x0 =>
  let x1 : meet w.U w.T w.W w.h := Classical.byContradiction (fun bad => d656 w bad)
  let x2 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d639 w bad)
  d415 w x0 x2 x1

lemma d660 (w : Witness) : ¬ pos w.O w.W w.h → False :=
  fun x0 =>
  let x1 : pos w.U w.W w.h := Classical.byContradiction (fun bad => d658 w bad)
  let x2 : ¬ pos w.O w.W w.U := (fun bad => d638 w bad)
  let x3 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d649 w bad)
  let x4 : ¬ pos w.T w.h w.W := (fun bad => d652 w bad)
  let x5 : ¬ pos w.T w.W w.U := (fun bad => d640 w bad)
  d366 w x3 x1 x2 x4 x0 x5

lemma d661 (w : Witness) : pos w.O w.h w.T → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.W w.h := (fun bad => d659 w bad)
  let x2 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d639 w bad)
  let x3 : ¬ pos w.T w.U w.h := (fun bad => d655 w bad)
  let x4 : ¬ pos w.O w.T w.W := (fun bad => d627 w bad)
  let x5 : ¬ pos w.O w.U w.T := (fun bad => d535 w bad)
  d313 w x0 x2 x5 x1 x4 x3

lemma d662 (w : Witness) : ¬ block w.O w.W w.h w.u w.e → False :=
  fun x0 =>
  let x1 : ¬ pos w.T w.W w.h := (fun bad => d659 w bad)
  let x2 : ¬ pos w.T w.u w.U := (fun bad => d646 w bad)
  let x3 : ¬ block w.U w.W w.h w.u w.e := (fun bad => d623 w bad)
  let x4 : ¬ pos w.T w.h w.W := (fun bad => d652 w bad)
  let x5 : ¬ block w.U w.u w.e w.W w.h := (fun bad => d657 w bad)
  let x6 : pos w.T w.U w.W := Classical.byContradiction (fun bad => d639 w bad)
  let x7 : ¬ block w.O w.u w.e w.W w.h := (fun bad => d630 w bad)
  let x8 : ¬ pos w.T w.W w.u := (fun bad => d617 w bad)
  let x9 : pos w.T w.W w.e := Classical.byContradiction (fun bad => d609 w bad)
  d508 w x1 x7 x0 x3 x4 x6 x5 x2 x8 x9

lemma d663 (w : Witness) : pos w.O w.h w.W → False :=
  fun x0 =>
  let x1 : pos w.O w.W w.h := Classical.byContradiction (fun bad => d660 w bad)
  d12 w x1 x0

lemma d664 (w : Witness) : ¬ pos w.O w.W w.u → False :=
  fun x0 =>
  let x1 : block w.O w.W w.h w.u w.e := Classical.byContradiction (fun bad => d662 w bad)
  d154 w x1 x0

lemma d665 (w : Witness) : ¬ pos w.O w.h w.u → False :=
  fun x0 =>
  let x1 : block w.O w.W w.h w.u w.e := Classical.byContradiction (fun bad => d662 w bad)
  d156 w x1 x0

lemma d666 (w : Witness) : pos w.O w.u w.W → False :=
  fun x0 =>
  let x1 : pos w.O w.W w.u := Classical.byContradiction (fun bad => d664 w bad)
  d7 w x0 x1

theorem impossible (w : Witness) : False :=
  let x0 : pos w.O w.h w.u := Classical.byContradiction (fun bad => d665 w bad)
  let x1 : ¬ pos w.O w.u w.W := (fun bad => d666 w bad)
  let x2 : ¬ pos w.O w.h w.T := (fun bad => d661 w bad)
  let x3 : pos w.O w.W w.T := Classical.byContradiction (fun bad => d649 w bad)
  let x4 : ¬ pos w.O w.T w.u := (fun bad => d532 w bad)
  let x5 : ¬ pos w.O w.h w.W := (fun bad => d663 w bad)
  d280 w x3 x0 x2 x1 x4 x5

end CaseFar
end Plane
end
end ChainLift

#print axioms ChainLift.Plane.CaseFar.impossible
