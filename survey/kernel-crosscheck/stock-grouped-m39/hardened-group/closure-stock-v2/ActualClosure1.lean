import GroupedExactPort
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    IO.println ((toJson ("module", m.toString, (← findOLean m).toString)).compress)
  for s in ["Replay.exportedNegative", "Pell.xy_succ_succ", "Peanlib.CheckedQuadPort.xy_succ_succ", "Pell.xn_succ_succ", "Peanlib.CheckedQuadPort.xn_succ_succ", "Pell.yn_succ_succ", "Peanlib.CheckedQuadPort.yn_succ_succ", "Pell.xz_succ_succ", "Peanlib.CheckedQuadPort.xz_succ_succ", "Pell.yz_succ_succ", "Peanlib.CheckedQuadPort.yz_succ_succ", "Pell.pellZd_succ_succ", "Peanlib.CheckedQuadPort.pellZd_succ_succ"] do
    let some idx := env.getModuleIdxFor? s.toName | throwError "declaration not imported"
    let name := env.header.moduleNames[idx.toNat]!
    IO.println ((toJson ("declaration", s, name.toString, (← findOLean name).toString)).compress)
