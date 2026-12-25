import IntInitPrimeSupport
import ExtReplay_8023228f2c6e6f69
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem natMod_lt {m:Int} {n:Nat} (hn:n≠0) : (m%Int.ofNat n).toNat<n :=
  natModLtCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative hn
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natMod_lt
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.natMod_lt
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natMod_lt"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.natMod_lt
  unless ax.isEmpty do throwError "Axioms in Int.natMod_lt: {ax}"
  logInfo "exact zero-axiom: Int.natMod_lt"
