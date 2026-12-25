import IntFibRecSupport
import IntFibReplay_fib_at_step
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.ENatPowCompare
theorem fib_eq_fib_add_two_sub_fib_add_one (n:Int) : iFib n=iFib (n+2)-iFib (n+1) :=
  fibStepSubRightCF IntFibReplay_fib_at_step.exportedNegative n
end Peanlib.IntFibRecPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_eq_fib_add_two_sub_fib_add_one
  let t ← getConstInfo ``Peanlib.IntFibRecPort.fib_eq_fib_add_two_sub_fib_add_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_eq_fib_add_two_sub_fib_add_one"
  let ax ← collectAxioms ``Peanlib.IntFibRecPort.fib_eq_fib_add_two_sub_fib_add_one
  unless ax.isEmpty do throwError "Axioms in Int.fib_eq_fib_add_two_sub_fib_add_one: {ax}"
  logInfo "exact zero-axiom: Int.fib_eq_fib_add_two_sub_fib_add_one"
