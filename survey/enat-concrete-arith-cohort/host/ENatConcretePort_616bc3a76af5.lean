import ENatConcreteSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_616bc3a76af5
import Lean.Util.CollectAxioms
namespace Peanlib.ENatConcrete
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem enatc_auto_enat_sub_sub_cancel : ∀ (a b:ENat), a≠etop→b≤a→a-(a-b)=b := by
  exact eSubCancelCF Replay_enatc_subcancel_616bc3a76af5.exportedNegative
end Peanlib.ENatConcrete

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.sub_sub_cancel
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_sub_sub_cancel
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.sub_sub_cancel"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_sub_sub_cancel
  unless ax.isEmpty do throwError "Axioms in ENat.sub_sub_cancel: {ax}"
  logInfo "exact zero-axiom: ENat.sub_sub_cancel"
