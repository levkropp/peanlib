import IntSqrtSupport
import IntSqrtReplay_sqrt_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntSqrtPort
open Peanlib.IntSqrt Peanlib.ENatPowCompare
theorem sqrt_ofNat (n:Nat) : iRoot (Int.ofNat n)=Int.ofNat n.sqrt :=
  iRootNatCF IntSqrtReplay_sqrt_total.exportedNegative n
end Peanlib.IntSqrtPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sqrt_ofNat
  let t ← getConstInfo ``Peanlib.IntSqrtPort.sqrt_ofNat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.sqrt_ofNat"
  let ax ← collectAxioms ``Peanlib.IntSqrtPort.sqrt_ofNat
  unless ax.isEmpty do throwError "Axioms in Int.sqrt_ofNat: {ax}"
  logInfo "exact zero-axiom: Int.sqrt_ofNat"
