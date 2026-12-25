import IntFibSupport
import IntFibReplay_fib_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibPort
open Peanlib.IntFib Peanlib.ENatPowCompare
theorem fib_of_nonneg {n:Int} (hn:0≤n) : iFib n=(fibNat n.toNat:Int) :=
  iFibNonnegCF IntFibReplay_fib_total.exportedNegative hn
end Peanlib.IntFibPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_of_nonneg
  let t ← getConstInfo ``Peanlib.IntFibPort.fib_of_nonneg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_of_nonneg"
  let ax ← collectAxioms ``Peanlib.IntFibPort.fib_of_nonneg
  unless ax.isEmpty do throwError "Axioms in Int.fib_of_nonneg: {ax}"
  logInfo "exact zero-axiom: Int.fib_of_nonneg"
