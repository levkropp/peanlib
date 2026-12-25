import IntFibSupport
import IntFibReplay_fib_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibPort
open Peanlib.IntFib Peanlib.ENatPowCompare
theorem fib_natCast (n:Nat) : iFib (n:Int)=(fibNat n:Int) :=
  iFibOfNatCF IntFibReplay_fib_total.exportedNegative n
end Peanlib.IntFibPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_natCast
  let t ← getConstInfo ``Peanlib.IntFibPort.fib_natCast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_natCast"
  let ax ← collectAxioms ``Peanlib.IntFibPort.fib_natCast
  unless ax.isEmpty do throwError "Axioms in Int.fib_natCast: {ax}"
  logInfo "exact zero-axiom: Int.fib_natCast"
