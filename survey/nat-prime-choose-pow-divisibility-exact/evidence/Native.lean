import Replay
import PowerChooseView
import Lean.Elab.Command
namespace Peanlib.PowerChooseNative
open Peanlib.PowerChooseView
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.PowerChooseView.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA prime-power binomial divisibility theorem interpretation mismatch"
  addDecl (.thmDecl {name := `Peanlib.PowerChooseNative.laws,levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
end Peanlib.PowerChooseNative
#print axioms Peanlib.PowerChooseNative.laws
