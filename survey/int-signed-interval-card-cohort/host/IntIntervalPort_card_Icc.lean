import IntIntervalSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalPort
open Peanlib.IntInterval
theorem card_Icc (a b:Int) : cardIcc a b=(b+1-a).toNat :=
  cardIccCF IntIntervalReplay_scope_list_sum_const.exportedNegative a b
end Peanlib.IntIntervalPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.card_Icc
  let t ← getConstInfo ``Peanlib.IntIntervalPort.card_Icc
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.card_Icc"
  let ax ← collectAxioms ``Peanlib.IntIntervalPort.card_Icc
  unless ax.isEmpty do throwError "Axioms in Int.card_Icc: {ax}"
  logInfo "exact zero-axiom: Int.card_Icc"
