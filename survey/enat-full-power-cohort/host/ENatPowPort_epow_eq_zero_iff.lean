import ENatPowSupport
import ENatPowReplay_power_pos
import Lean.Util.CollectAxioms
namespace Peanlib.ENatPowPort
open Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem epow_eq_zero_iff {x y:ENat} : epow x y=ezero ↔ x=ezero ∧ y≠ezero :=
  ePowEqZero ENatPowReplay_power_pos.exportedNegative x y
end Peanlib.ENatPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.epow_eq_zero_iff
  let t ← getConstInfo ``Peanlib.ENatPowPort.epow_eq_zero_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.epow_eq_zero_iff"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.epow_eq_zero_iff
  unless ax.isEmpty do throwError "Axioms in ENat.epow_eq_zero_iff: {ax}"
  logInfo "exact zero-axiom: ENat.epow_eq_zero_iff"
