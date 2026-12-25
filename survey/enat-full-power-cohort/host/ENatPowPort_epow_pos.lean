import ENatPowSupport
import ENatPowReplay_power_pos
import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem epow_pos {x y:ENat} (h:x≠ezero) : ezero<epow x y :=
  ePowPos ENatPowReplay_power_pos.exportedNegative h
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.epow_pos
  let t ← getConstInfo ``Peanlib.ENatPowPort.epow_pos
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.epow_pos"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.epow_pos
  unless ax.isEmpty do throwError "Axioms in ENat.epow_pos: {ax}"
  logInfo "exact zero-axiom: ENat.epow_pos"
