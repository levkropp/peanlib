import IntFibSupport
import IntFibReplay_fib_start_zero
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibPort
open Peanlib.IntFib Peanlib.ENatPowCompare
theorem fib_zero : iFib 0=0 :=
  iFibZeroCF IntFibReplay_fib_start_zero.exportedNegative
end Peanlib.IntFibPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_zero
  let t ← getConstInfo ``Peanlib.IntFibPort.fib_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_zero"
  let ax ← collectAxioms ``Peanlib.IntFibPort.fib_zero
  unless ax.isEmpty do throwError "Axioms in Int.fib_zero: {ax}"
  logInfo "exact zero-axiom: Int.fib_zero"
