import ENatPowSupport
import ENatPowReplay_power_mul_exponents
import ENatPowReplay_power_mono_exponent
import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem epow_mul {x y z:ENat} : epow x (emul y z)=epow (epow x y) z :=
  ePowMul ENatPowReplay_power_mul_exponents.exportedNegative ENatPowReplay_power_mono_exponent.exportedNegative x y z
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.epow_mul
  let t ← getConstInfo ``Peanlib.ENatPowPort.epow_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.epow_mul"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.epow_mul
  unless ax.isEmpty do throwError "Axioms in ENat.epow_mul: {ax}"
  logInfo "exact zero-axiom: ENat.epow_mul"
