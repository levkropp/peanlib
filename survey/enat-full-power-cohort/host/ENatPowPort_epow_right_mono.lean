import ENatPowSupport
import ENatPowReplay_power_mono_exponent
import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem epow_right_mono {x:ENat} (h:x≠ezero) : ∀ {y z:ENat},y≤z→epow x y≤epow x z :=
  ePowRightMono ENatPowReplay_power_mono_exponent.exportedNegative h
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.epow_right_mono
  let t ← getConstInfo ``Peanlib.ENatPowPort.epow_right_mono
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.epow_right_mono"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.epow_right_mono
  unless ax.isEmpty do throwError "Axioms in ENat.epow_right_mono: {ax}"
  logInfo "exact zero-axiom: ENat.epow_right_mono"
