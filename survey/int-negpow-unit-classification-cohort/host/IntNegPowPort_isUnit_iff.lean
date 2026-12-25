import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem isUnit_iff {u:Int} : iUnit u↔u=1∨u=-1 :=
  signUnitCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isUnit_iff
  let t ← getConstInfo ``Peanlib.IntNegPowPort.isUnit_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isUnit_iff"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.isUnit_iff
  unless ax.isEmpty do throwError "Axioms in Int.isUnit_iff: {ax}"
  logInfo "exact zero-axiom: Int.isUnit_iff"
