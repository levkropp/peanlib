import ENatPowSupport

import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem epow_def {x y:ENat} : epow x y=ePowDefRhs x y :=
  ePowDef Peanlib.ENatPowChecked.power_total.exportedNegative x y
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.epow_def
  let t ← getConstInfo ``Peanlib.ENatPowPort.epow_def
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.epow_def"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.epow_def
  unless ax.isEmpty do throwError "Axioms in ENat.epow_def: {ax}"
  logInfo "exact zero-axiom: ENat.epow_def"
