import IntUnitSupport
import ENatPowReplay_power_one_base
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem neg_one_pow_ne_zero {n:Nat} : Int.pow (-1) n≠0 :=
  negOnePowNonzeroCF ENatPowReplay_power_one_base.exportedNegative n
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.neg_one_pow_ne_zero
  let t ← getConstInfo ``Peanlib.IntUnitPort.neg_one_pow_ne_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.neg_one_pow_ne_zero"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.neg_one_pow_ne_zero
  unless ax.isEmpty do throwError "Axioms in Int.neg_one_pow_ne_zero: {ax}"
  logInfo "exact zero-axiom: Int.neg_one_pow_ne_zero"
