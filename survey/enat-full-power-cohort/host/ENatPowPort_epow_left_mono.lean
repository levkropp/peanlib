import ENatPowSupport
import ENatPowReplay_power_mono_base
import ENatPowReplay_power_pos
import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem epow_left_mono {y:ENat} : ∀ {x z:ENat},x≤z→epow x y≤epow z y :=
  ePowLeftMono ENatPowReplay_power_mono_base.exportedNegative ENatPowReplay_power_pos.exportedNegative
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.epow_left_mono
  let t ← getConstInfo ``Peanlib.ENatPowPort.epow_left_mono
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.epow_left_mono"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.epow_left_mono
  unless ax.isEmpty do throwError "Axioms in ENat.epow_left_mono: {ax}"
  logInfo "exact zero-axiom: ENat.epow_left_mono"
