import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem natAbs_of_isUnit {u:Int} (h:iUnit u) : u.natAbs=1 :=
  (intUnitMagCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u).mp h
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_of_isUnit
  let t ← getConstInfo ``Peanlib.IntNegPowPort.natAbs_of_isUnit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natAbs_of_isUnit"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.natAbs_of_isUnit
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_of_isUnit: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_of_isUnit"
