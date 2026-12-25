import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem units_eq_one_or (u:iu) : u=uOne∨u=uNegOne :=
  unitsOneOrCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.units_eq_one_or
  let t ← getConstInfo ``Peanlib.IntNegPowPort.units_eq_one_or
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.units_eq_one_or"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.units_eq_one_or
  unless ax.isEmpty do throwError "Axioms in Int.units_eq_one_or: {ax}"
  logInfo "exact zero-axiom: Int.units_eq_one_or"
