import IntInitPrimeSupport
import ExtReplay_8023228f2c6e6f69
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
namespace Peanlib.IntInitPrimePort
open Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt
theorem fdiv_fdiv_eq_fdiv_mul (m:Int) {n k:Int} (hn:0≤n) (hk:0≤k) : Int.fdiv (Int.fdiv m n) k=Int.fdiv m (n*k) :=
  fdivCompCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative m hn hk
end Peanlib.IntInitPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fdiv_fdiv_eq_fdiv_mul
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.fdiv_fdiv_eq_fdiv_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fdiv_fdiv_eq_fdiv_mul"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.fdiv_fdiv_eq_fdiv_mul
  unless ax.isEmpty do throwError "Axioms in Int.fdiv_fdiv_eq_fdiv_mul: {ax}"
  logInfo "exact zero-axiom: Int.fdiv_fdiv_eq_fdiv_mul"
