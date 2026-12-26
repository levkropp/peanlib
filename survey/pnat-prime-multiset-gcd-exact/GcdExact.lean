import GcdFactorReplay
import GcdNative
namespace Peanlib.PNatGcdExact
open Peanlib.PNatGcdFactors
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `GcdFactorReplay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.PNatGcdFactors.GcdLaw
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full gcd factor prime exponent minimum formula mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PNatGcdExact.laws,levelParams:=[],type:=ty,value:=mkConst `GcdFactorReplay.exportedNegative})



theorem exact : GcdType := exactFrom laws
end Peanlib.PNatGcdExact
#print axioms Peanlib.PNatGcdExact.exact
