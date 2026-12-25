import IntInitPrimeSupport
import ExtReplay_8023228f2c6e6f69
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem natCast_mod (m n:Nat) : Int.ofNat (m%n)=Int.ofNat m%Int.ofNat n :=
  (natCastDivModCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n).2
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natCast_mod
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.natCast_mod
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natCast_mod"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.natCast_mod
  unless ax.isEmpty do throwError "Axioms in Int.natCast_mod: {ax}"
  logInfo "exact zero-axiom: Int.natCast_mod"
