import IntUnitSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem units_sq (u:iu) : uPow u 2=uOne :=
  unitSqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.units_sq
  let t ← getConstInfo ``Peanlib.IntUnitPort.units_sq
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.units_sq"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.units_sq
  unless ax.isEmpty do throwError "Axioms in Int.units_sq: {ax}"
  logInfo "exact zero-axiom: Int.units_sq"
