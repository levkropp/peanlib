import IntIntervalSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalPort
open Peanlib.IntInterval
theorem card_Ico (a b:Int) : cardIco a b=(b-a).toNat :=
  cardIcoCF IntIntervalReplay_scope_list_sum_const.exportedNegative a b
end Peanlib.IntIntervalPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.card_Ico
  let t ← getConstInfo ``Peanlib.IntIntervalPort.card_Ico
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.card_Ico"
  let ax ← collectAxioms ``Peanlib.IntIntervalPort.card_Ico
  unless ax.isEmpty do throwError "Axioms in Int.card_Ico: {ax}"
  logInfo "exact zero-axiom: Int.card_Ico"
