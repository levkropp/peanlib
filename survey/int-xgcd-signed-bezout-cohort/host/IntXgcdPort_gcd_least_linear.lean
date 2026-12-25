import IntXgcdSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntXgcdPort
open Peanlib.IntXgcd Peanlib.Compare
theorem gcd_least_linear {a b:Int} (ha:a≠0) : linearPos a b (Int.gcd a b) ∧ ∀ n:Nat,linearPos a b n→Int.gcd a b≤n :=
  gcdLeastLinearCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative ha
end Peanlib.IntXgcdPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_least_linear
  let t ← getConstInfo ``Peanlib.IntXgcdPort.gcd_least_linear
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_least_linear"
  let ax ← collectAxioms ``Peanlib.IntXgcdPort.gcd_least_linear
  unless ax.isEmpty do throwError "Axioms in Int.gcd_least_linear: {ax}"
  logInfo "exact zero-axiom: Int.gcd_least_linear"
