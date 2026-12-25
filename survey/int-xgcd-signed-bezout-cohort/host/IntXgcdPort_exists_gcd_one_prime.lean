import IntXgcdSupport
import IntXgcdReplay_gcd_scale
import Lean.Util.CollectAxioms
namespace Peanlib.IntXgcdPort
open Peanlib.IntXgcd Peanlib.Compare
theorem exists_gcd_one_prime {m n:Int} (H:0<Int.gcd m n) : ∃ (g:Nat) (a b:Int),0<g ∧ Int.gcd a b=1 ∧ m=a*(g:Int) ∧ n=b*(g:Int) :=
  existsGcdOnePrimeCF IntXgcdReplay_gcd_scale.exportedNegative H
end Peanlib.IntXgcdPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.exists_gcd_one'
  let t ← getConstInfo ``Peanlib.IntXgcdPort.exists_gcd_one_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.exists_gcd_one'"
  let ax ← collectAxioms ``Peanlib.IntXgcdPort.exists_gcd_one_prime
  unless ax.isEmpty do throwError "Axioms in Int.exists_gcd_one': {ax}"
  logInfo "exact zero-axiom: Int.exists_gcd_one'"
