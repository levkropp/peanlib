import IntFibRecSupport
import IntFibReplay_nat_fib_gcd
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.ENatPowCompare
theorem gcd_fib (m n:Int) : Int.gcd (iFib m) (iFib n)=fibNat (Int.gcd m n) :=
  fibGcdSignedCF IntFibReplay_nat_fib_gcd.exportedNegative m n
end Peanlib.IntFibRecPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_fib
  let t ← getConstInfo ``Peanlib.IntFibRecPort.gcd_fib
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_fib"
  let ax ← collectAxioms ``Peanlib.IntFibRecPort.gcd_fib
  unless ax.isEmpty do throwError "Axioms in Int.gcd_fib: {ax}"
  logInfo "exact zero-axiom: Int.gcd_fib"
