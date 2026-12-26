import Replay
import PrimeNativeView
import Lean.Elab.Command
namespace Peanlib.PrimeNativePA
open Peanlib.PrimeNativeView
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.PrimeNativeView.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA prime equivalence interpretation mismatch"
  addDecl (.thmDecl {name := `Peanlib.PrimeNativePA.laws,levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
end Peanlib.PrimeNativePA
#print axioms Peanlib.PrimeNativePA.laws
