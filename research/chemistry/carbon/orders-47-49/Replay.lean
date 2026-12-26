import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT

/-! An independent executable using the soundness-proved LRAT checker in Lean 4.33.1.
The executable runs compiled code. It does not export one theorem per instance. -/

open Std.Sat Std.Tactic.BVDecide

namespace CarbonReplay

def accepts (cnf : CNF Nat) (steps : Array LRAT.IntAction) : Bool :=
  cnf.clauses.contains [] || LRAT.check steps cnf

theorem accepts_sound {cnf : CNF Nat} {steps : Array LRAT.IntAction}
    (h : accepts cnf steps) : cnf.Unsat := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hm : [] ∈ cnf.clauses := by simpa using h
    intro a
    apply Bool.eq_false_iff.mpr
    intro hall
    obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp hm
    have hh := Array.all_eq_true.mp hall i hi
    rw [he] at hh
    simp [CNF.Clause.eval] at hh
  · exact LRAT.check_sound _ _ h

/-- Accept only the one-clause-per-line syntax written by verify.py.
Reprint via the standard library and compare, including the header. -/
def readCNF (file : System.FilePath) : IO (CNF Nat) := do
  let data ← IO.FS.readFile file
  let mut cnf : CNF Nat := CNF.empty
  for line in (data.splitOn "\n").drop 1 do
    if line == "" then continue
    let mut cl : CNF.Clause Nat := []
    for word in line.splitOn " " do
      if word == "" || word == "0" then continue
      let some lit := word.toInt? | throw (IO.userError "bad literal")
      cl := (lit.natAbs - 1, lit > 0) :: cl
    cnf := cnf.add cl.reverse
  if cnf.dimacs != data.replace "\n 0" "\n0" then
    throw (IO.userError "failed DIMACS round trip")
  return cnf

end CarbonReplay

def main (args : List String) : IO Unit := do
  let [input,proof] := args | throw (IO.userError "pass DIMACS and LRAT file names")
  let cnf ← CarbonReplay.readCNF input
  let steps ← if cnf.clauses.contains [] then pure #[] else LRAT.loadLRATProof proof
  if !CarbonReplay.accepts cnf steps then
    throw (IO.userError "Lean checker rejected proof")
  IO.println "ACCEPTED"
