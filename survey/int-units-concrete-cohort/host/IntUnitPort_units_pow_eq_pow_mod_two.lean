import IntUnitSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem units_pow_eq_pow_mod_two (u:iu) (n:Nat) : uPow u n=uPow u (n%2) :=
  unitPowModCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u n
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.units_pow_eq_pow_mod_two
  let t ← getConstInfo ``Peanlib.IntUnitPort.units_pow_eq_pow_mod_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.units_pow_eq_pow_mod_two"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.units_pow_eq_pow_mod_two
  unless ax.isEmpty do throwError "Axioms in Int.units_pow_eq_pow_mod_two: {ax}"
  logInfo "exact zero-axiom: Int.units_pow_eq_pow_mod_two"
