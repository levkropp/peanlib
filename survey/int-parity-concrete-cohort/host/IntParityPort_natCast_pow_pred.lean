import IntParitySupport
import ENatPowReplay_power_pos
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem natCast_pow_pred (b p:Nat) (h:0<b) : Int.ofNat (Nat.pow b p-1)=Int.pow (Int.ofNat b) p-1 :=
  castPowPredCF ENatPowReplay_power_pos.exportedNegative b p h
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natCast_pow_pred
  let t ← getConstInfo ``Peanlib.IntParityPort.natCast_pow_pred
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natCast_pow_pred"
  let ax ← collectAxioms ``Peanlib.IntParityPort.natCast_pow_pred
  unless ax.isEmpty do throwError "Axioms in Int.natCast_pow_pred: {ax}"
  logInfo "exact zero-axiom: Int.natCast_pow_pred"
