import IntFibSupport
import IntFibReplay_fib_positive
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibPort
open Peanlib.IntFib Peanlib.ENatPowCompare
theorem fib_eq_zero {n:Int} : iFib n=0↔n=0 :=
  iFibEqZeroCF IntFibReplay_fib_positive.exportedNegative n
end Peanlib.IntFibPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_eq_zero
  let t ← getConstInfo ``Peanlib.IntFibPort.fib_eq_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_eq_zero"
  let ax ← collectAxioms ``Peanlib.IntFibPort.fib_eq_zero
  unless ax.isEmpty do throwError "Axioms in Int.fib_eq_zero: {ax}"
  logInfo "exact zero-axiom: Int.fib_eq_zero"
