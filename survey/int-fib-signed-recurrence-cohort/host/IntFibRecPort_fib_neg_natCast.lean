import IntFibRecSupport
import IntFibReplay_fib_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.ENatPowCompare
theorem fib_neg_natCast (n:Nat) : iFib (-(n:Int))=Int.pow (-1) (n+1)*(fibNat n:Int) :=
  fibNegNatPowCF IntFibReplay_fib_total.exportedNegative n
end Peanlib.IntFibRecPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.fib_neg_natCast
  let t ← getConstInfo ``Peanlib.IntFibRecPort.fib_neg_natCast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.fib_neg_natCast"
  let ax ← collectAxioms ``Peanlib.IntFibRecPort.fib_neg_natCast
  unless ax.isEmpty do throwError "Axioms in Int.fib_neg_natCast: {ax}"
  logInfo "exact zero-axiom: Int.fib_neg_natCast"
