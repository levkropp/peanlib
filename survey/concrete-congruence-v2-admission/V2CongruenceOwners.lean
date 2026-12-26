import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Lean.DeclarationRange
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (n,m,line) in [(`Nat.add_modEq_left,`Mathlib.Data.Nat.ModEq,348),(`Nat.add_modEq_right,`Mathlib.Data.Nat.ModEq,350),(`Int.add_modEq_left,`Mathlib.Data.Int.ModEq,356),(`Int.add_modEq_right,`Mathlib.Data.Int.ModEq,358)] do
    let some (.thmInfo _) := env.find? n | throwError "missing theorem"
    let some idx := env.getModuleIdxFor? n | throwError "missing owner"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "wrong owner"
    let some ranges ← Lean.findDeclarationRanges? n | throwError "missing range"
    unless ranges.range.pos.line == line do throwError "wrong exact range"
    IO.println s!"{n} {m} {line}"
