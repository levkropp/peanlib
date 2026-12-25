import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem isUnit_iff_natAbs_eq {u:Int} : iUnit u↔u.natAbs=1 :=
  intUnitMagCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isUnit_iff_natAbs_eq
  let t ← getConstInfo ``Peanlib.IntNegPowPort.isUnit_iff_natAbs_eq
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isUnit_iff_natAbs_eq"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.isUnit_iff_natAbs_eq
  unless ax.isEmpty do throwError "Axioms in Int.isUnit_iff_natAbs_eq: {ax}"
  logInfo "exact zero-axiom: Int.isUnit_iff_natAbs_eq"
