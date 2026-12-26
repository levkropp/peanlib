import LucasDigitFormal
import DigitView
import Lean.Elab.Command
namespace Peanlib.LucasDigitNative
open Peanlib.LucasDigitView
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Peanlib.LucasDigitFormal.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.LucasDigitView.DigitLaw
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA finite digit-product interpretation mismatch"
  addDecl (.thmDecl {name := `Peanlib.LucasDigitNative.laws,levelParams := [],type := ty,value := mkConst `Peanlib.LucasDigitFormal.exportedNegative})
end Peanlib.LucasDigitNative
#print axioms Peanlib.LucasDigitNative.laws
