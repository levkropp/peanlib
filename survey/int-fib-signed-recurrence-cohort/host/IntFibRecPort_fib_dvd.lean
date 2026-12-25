import IntFibRecSupport
import IntFibReplay_nat_fib_gcd
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.ENatPowCompare
theorem fib_dvd (m n:Int) (h:m∣n) : iFib m∣iFib n :=
  fibDvdSignedCF IntFibReplay_nat_fib_gcd.exportedNegative m n h
end Peanlib.IntFibRecPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_dvd
  let t ← getConstInfo ``Peanlib.IntFibRecPort.fib_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_dvd"
  let ax ← collectAxioms ``Peanlib.IntFibRecPort.fib_dvd
  unless ax.isEmpty do throwError "Axioms in Int.fib_dvd: {ax}"
  logInfo "exact zero-axiom: Int.fib_dvd"
