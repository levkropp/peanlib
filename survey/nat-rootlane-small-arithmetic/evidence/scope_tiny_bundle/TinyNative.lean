import Replay
import TinyView
import Lean.Elab.Command
namespace Peanlib.TinyNative
open Peanlib.TinyView
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.TinyView.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA natural tiny interpretation mismatch"
  addDecl (.thmDecl {name := `Peanlib.TinyNative.laws,levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
end Peanlib.TinyNative
#print axioms Peanlib.TinyNative.laws
