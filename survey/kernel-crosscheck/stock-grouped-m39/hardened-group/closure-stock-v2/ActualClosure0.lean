import GroupedExactPort
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    IO.println ((toJson ("module", m.toString, (← findOLean m).toString)).compress)
  for s in ["Replay.exportedNegative", "Int.eight_dvd_sq_sub_one_of_odd", "Peanlib.CheckedOddSquarePort.int_eight_dvd", "Int.sq_mod_four_eq_one_of_odd", "Peanlib.CheckedOddSquarePort.int_sq_mod_four", "Nat.eight_dvd_sq_sub_one_of_odd", "Peanlib.CheckedOddSquarePort.nat_eight_dvd"] do
    let some idx := env.getModuleIdxFor? s.toName | throwError "declaration not imported"
    let name := env.header.moduleNames[idx.toNat]!
    IO.println ((toJson ("declaration", s, name.toString, (← findOLean name).toString)).compress)
