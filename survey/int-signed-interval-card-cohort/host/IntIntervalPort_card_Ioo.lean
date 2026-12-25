import IntIntervalSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalPort
open Peanlib.IntInterval
theorem card_Ioo (a b:Int) : cardIoo a b=(b-a-1).toNat :=
  cardIooCF IntIntervalReplay_scope_list_sum_const.exportedNegative a b
end Peanlib.IntIntervalPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.card_Ioo
  let t ← getConstInfo ``Peanlib.IntIntervalPort.card_Ioo
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.card_Ioo"
  let ax ← collectAxioms ``Peanlib.IntIntervalPort.card_Ioo
  unless ax.isEmpty do throwError "Axioms in Int.card_Ioo: {ax}"
  logInfo "exact zero-axiom: Int.card_Ioo"
