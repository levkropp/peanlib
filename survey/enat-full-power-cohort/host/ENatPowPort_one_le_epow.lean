import ENatPowSupport
import ENatPowReplay_power_pos
import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem one_le_epow {x y:ENat} (h:x≠ezero) : eone≤epow x y :=
  ePowOneLe ENatPowReplay_power_pos.exportedNegative h
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.one_le_epow
  let t ← getConstInfo ``Peanlib.ENatPowPort.one_le_epow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.one_le_epow"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.one_le_epow
  unless ax.isEmpty do throwError "Axioms in ENat.one_le_epow: {ax}"
  logInfo "exact zero-axiom: ENat.one_le_epow"
