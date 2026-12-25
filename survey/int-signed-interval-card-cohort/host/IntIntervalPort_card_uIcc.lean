import IntIntervalSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalPort
open Peanlib.IntInterval
theorem card_uIcc (a b:Int) : cardUIcc a b=(b-a).natAbs+1 :=
  cardUIccCF IntIntervalReplay_scope_list_sum_const.exportedNegative a b
end Peanlib.IntIntervalPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.card_uIcc
  let t ← getConstInfo ``Peanlib.IntIntervalPort.card_uIcc
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.card_uIcc"
  let ax ← collectAxioms ``Peanlib.IntIntervalPort.card_uIcc
  unless ax.isEmpty do throwError "Axioms in Int.card_uIcc: {ax}"
  logInfo "exact zero-axiom: Int.card_uIcc"
