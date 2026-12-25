import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem units_ne_iff_eq_neg {u v:iu} : u≠v↔u=uNeg v :=
  unitsNeNegCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u v
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.units_ne_iff_eq_neg
  let t ← getConstInfo ``Peanlib.IntNegPowPort.units_ne_iff_eq_neg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.units_ne_iff_eq_neg"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.units_ne_iff_eq_neg
  unless ax.isEmpty do throwError "Axioms in Int.units_ne_iff_eq_neg: {ax}"
  logInfo "exact zero-axiom: Int.units_ne_iff_eq_neg"
