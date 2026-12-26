import Replay
import Graph
import Lean.Elab.Command
namespace Peanlib.PNatFactorsNative
open Peanlib.PNatFactorsGraph
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.PNatFactorsGraph.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA list trace interpretation mismatch"
  addDecl (.thmDecl {name := `Peanlib.PNatFactorsNative.laws,levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
end Peanlib.PNatFactorsNative
#print axioms Peanlib.PNatFactorsNative.laws
