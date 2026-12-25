import IntFibRecSupport
import IntFibReplay_fib_at_step
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.ENatPowCompare
theorem fib_add_two (n:Int) : iFib (n+2)=iFib n+iFib (n+1) :=
  fibStepSignedCF IntFibReplay_fib_at_step.exportedNegative n
end Peanlib.IntFibRecPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_add_two
  let t ← getConstInfo ``Peanlib.IntFibRecPort.fib_add_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_add_two"
  let ax ← collectAxioms ``Peanlib.IntFibRecPort.fib_add_two
  unless ax.isEmpty do throwError "Axioms in Int.fib_add_two: {ax}"
  logInfo "exact zero-axiom: Int.fib_add_two"
