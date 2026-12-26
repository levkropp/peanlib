import Replay
import LucasView
import Lean.Elab.Command
namespace Peanlib.LucasNative
open Peanlib.LucasView
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.LucasView.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA Lucas theorem interpretation mismatch"
  addDecl (.thmDecl {name := `Peanlib.LucasNative.laws,levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
end Peanlib.LucasNative
#print axioms Peanlib.LucasNative.laws
