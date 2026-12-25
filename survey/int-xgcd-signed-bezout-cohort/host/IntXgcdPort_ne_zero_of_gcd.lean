import IntXgcdSupport
import IntXgcdReplay_gcd_zero_left
import Lean.Util.CollectAxioms
namespace Peanlib.IntXgcdPort
open Peanlib.IntXgcd Peanlib.Compare
theorem ne_zero_of_gcd {x y:Int} (hc:Int.gcd x y≠0) : x≠0∨y≠0 :=
  gcdNonzeroCF IntXgcdReplay_gcd_zero_left.exportedNegative hc
end Peanlib.IntXgcdPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ne_zero_of_gcd
  let t ← getConstInfo ``Peanlib.IntXgcdPort.ne_zero_of_gcd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ne_zero_of_gcd"
  let ax ← collectAxioms ``Peanlib.IntXgcdPort.ne_zero_of_gcd
  unless ax.isEmpty do throwError "Axioms in Int.ne_zero_of_gcd: {ax}"
  logInfo "exact zero-axiom: Int.ne_zero_of_gcd"
