import IntFibSupport
import IntFibReplay_nat_fib_two
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibPort
open Peanlib.IntFib Peanlib.ENatPowCompare
theorem fib_two : iFib 2=1 :=
  iFibTwoCF IntFibReplay_nat_fib_two.exportedNegative
end Peanlib.IntFibPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_two
  let t ← getConstInfo ``Peanlib.IntFibPort.fib_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_two"
  let ax ← collectAxioms ``Peanlib.IntFibPort.fib_two
  unless ax.isEmpty do throwError "Axioms in Int.fib_two: {ax}"
  logInfo "exact zero-axiom: Int.fib_two"
