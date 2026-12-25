import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem isUnit_ne_iff_eq_neg {u v:Int} (hu:iUnit u) (hv:iUnit v) : u≠v↔u=-v :=
  twoUnitsNeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative hu hv
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isUnit_ne_iff_eq_neg
  let t ← getConstInfo ``Peanlib.IntNegPowPort.isUnit_ne_iff_eq_neg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isUnit_ne_iff_eq_neg"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.isUnit_ne_iff_eq_neg
  unless ax.isEmpty do throwError "Axioms in Int.isUnit_ne_iff_eq_neg: {ax}"
  logInfo "exact zero-axiom: Int.isUnit_ne_iff_eq_neg"
