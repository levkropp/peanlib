import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem coe_negOnePow_natCast (n:Nat) : uVal (negPow (Int.ofNat n))=Int.pow (-1) n :=
  negPowNatCastCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.coe_negOnePow_natCast
  let t ← getConstInfo ``Peanlib.IntNegPowPort.coe_negOnePow_natCast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.coe_negOnePow_natCast"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.coe_negOnePow_natCast
  unless ax.isEmpty do throwError "Axioms in Int.coe_negOnePow_natCast: {ax}"
  logInfo "exact zero-axiom: Int.coe_negOnePow_natCast"
