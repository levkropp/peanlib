import LegendreSemanticProof
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
#check @legendreSym.eq_pow
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `legendreSym.eq_pow | throwError "source missing"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.LegendreSemantic.rawTarget) | throwError "full raw type changed"
  let mut deps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for a in ← collectAxioms c do
      unless deps.contains a do deps := deps.push a
  logInfo (toJson (deps.map Name.toString)).compress
