import IntSqrtSupport
import IntSqrtReplay_sqrt_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntSqrtPort
open Peanlib.IntSqrt Peanlib.ENatPowCompare
theorem sqrt_natCast (n:Nat) : iRoot (n:Int)=(n.sqrt:Int) :=
  iRootNatCF IntSqrtReplay_sqrt_total.exportedNegative n
end Peanlib.IntSqrtPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sqrt_natCast
  let t ← getConstInfo ``Peanlib.IntSqrtPort.sqrt_natCast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.sqrt_natCast"
  let ax ← collectAxioms ``Peanlib.IntSqrtPort.sqrt_natCast
  unless ax.isEmpty do throwError "Axioms in Int.sqrt_natCast: {ax}"
  logInfo "exact zero-axiom: Int.sqrt_natCast"
