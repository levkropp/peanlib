import IntFibSupport
import IntFibReplay_fib_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibPort
open Peanlib.IntFib Peanlib.ENatPowCompare
theorem fib_two_mul_add_one_eq_natFib_natAbs {n:Int} : iFib (2*n+1)=(fibNat (2*n+1).natAbs:Int) :=
  iFibOddCF IntFibReplay_fib_total.exportedNegative ⟨n,rfl⟩
end Peanlib.IntFibPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_two_mul_add_one_eq_natFib_natAbs
  let t ← getConstInfo ``Peanlib.IntFibPort.fib_two_mul_add_one_eq_natFib_natAbs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_two_mul_add_one_eq_natFib_natAbs"
  let ax ← collectAxioms ``Peanlib.IntFibPort.fib_two_mul_add_one_eq_natFib_natAbs
  unless ax.isEmpty do throwError "Axioms in Int.fib_two_mul_add_one_eq_natFib_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.fib_two_mul_add_one_eq_natFib_natAbs"
