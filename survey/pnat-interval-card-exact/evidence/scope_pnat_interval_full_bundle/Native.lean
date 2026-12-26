import Replay
import FullView
import Lean.Elab.Command
namespace Peanlib.PNatIntervalNative
open Peanlib.PNatIntervalFullView
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.PNatIntervalFullView.FullBundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "positive range and unordered span PA interpretation mismatch"
  addDecl (.thmDecl {name := `Peanlib.PNatIntervalNative.laws,levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
end Peanlib.PNatIntervalNative
#print axioms Peanlib.PNatIntervalNative.laws
