import ENatPowSupport
import ENatPowReplay_power_mul_bases
import ENatPowReplay_power_pos
import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem mul_epow {x y z:ENat} : epow (emul x y) z=emul (epow x z) (epow y z) :=
  eMulPow ENatPowReplay_power_mul_bases.exportedNegative ENatPowReplay_power_pos.exportedNegative x y z
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.mul_epow
  let t ← getConstInfo ``Peanlib.ENatPowPort.mul_epow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.mul_epow"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.mul_epow
  unless ax.isEmpty do throwError "Axioms in ENat.mul_epow: {ax}"
  logInfo "exact zero-axiom: ENat.mul_epow"
