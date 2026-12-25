import IntInitPrimeSupport
import ExtReplay_8023228f2c6e6f69
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem natCast_div (m n:Nat) : Int.ofNat (m/n)=Int.ofNat m/Int.ofNat n :=
  (natCastDivModCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n).1
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natCast_div
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.natCast_div
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natCast_div"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.natCast_div
  unless ax.isEmpty do throwError "Axioms in Int.natCast_div: {ax}"
  logInfo "exact zero-axiom: Int.natCast_div"
