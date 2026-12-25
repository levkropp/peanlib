import ENatPowSupport
import ENatPowReplay_power_add_exponents
import ENatPowReplay_power_pos
import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem epow_add {x y z:ENat} : epow x (y+z)=emul (epow x y) (epow x z) :=
  eAddPow ENatPowReplay_power_add_exponents.exportedNegative ENatPowReplay_power_pos.exportedNegative x y z
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.epow_add
  let t ← getConstInfo ``Peanlib.ENatPowPort.epow_add
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.epow_add"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.epow_add
  unless ax.isEmpty do throwError "Axioms in ENat.epow_add: {ax}"
  logInfo "exact zero-axiom: ENat.epow_add"
