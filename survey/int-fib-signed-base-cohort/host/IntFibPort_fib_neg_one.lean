import IntFibSupport
import IntFibReplay_fib_start_one
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibPort
open Peanlib.IntFib Peanlib.ENatPowCompare
theorem fib_neg_one : iFib (-1)=1 :=
  iFibNegOneCF IntFibReplay_fib_start_one.exportedNegative
end Peanlib.IntFibPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_neg_one
  let t ← getConstInfo ``Peanlib.IntFibPort.fib_neg_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_neg_one"
  let ax ← collectAxioms ``Peanlib.IntFibPort.fib_neg_one
  unless ax.isEmpty do throwError "Axioms in Int.fib_neg_one: {ax}"
  logInfo "exact zero-axiom: Int.fib_neg_one"
