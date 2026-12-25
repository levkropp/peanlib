import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem isUnit_add_isUnit_eq_isUnit_add_isUnit {a b c d:Int} (ha:iUnit a) (hb:iUnit b) (hc:iUnit c) (hd:iUnit d) : a+b=c+d↔(a=c∧b=d)∨(a=d∧b=c) :=
  unitAddPermutationCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative ha hb hc hd
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isUnit_add_isUnit_eq_isUnit_add_isUnit
  let t ← getConstInfo ``Peanlib.IntNegPowPort.isUnit_add_isUnit_eq_isUnit_add_isUnit
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isUnit_add_isUnit_eq_isUnit_add_isUnit"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.isUnit_add_isUnit_eq_isUnit_add_isUnit
  unless ax.isEmpty do throwError "Axioms in Int.isUnit_add_isUnit_eq_isUnit_add_isUnit: {ax}"
  logInfo "exact zero-axiom: Int.isUnit_add_isUnit_eq_isUnit_add_isUnit"
