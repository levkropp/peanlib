import IntParitySupport
import ENatPowReplay_power_pos
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem coe_nat_two_pow_pred (p:Nat) : Int.ofNat (Nat.pow 2 p-1)=Int.pow (2:Int) p-1 :=
  castPowPredCF ENatPowReplay_power_pos.exportedNegative 2 p (by decide)
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.coe_nat_two_pow_pred
  let t ← getConstInfo ``Peanlib.IntParityPort.coe_nat_two_pow_pred
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.coe_nat_two_pow_pred"
  let ax ← collectAxioms ``Peanlib.IntParityPort.coe_nat_two_pow_pred
  unless ax.isEmpty do throwError "Axioms in Int.coe_nat_two_pow_pred: {ax}"
  logInfo "exact zero-axiom: Int.coe_nat_two_pow_pred"
