import NatIntervalCountSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.NatIntervalCountPort
open Peanlib.NatIntervalCount Peanlib.IntIntervalCount Peanlib.RatCoreBridge Peanlib.RatDivisionBridge Peanlib.NNRatCeilSupport
theorem count_modEq_card (b:Nat) {r:Nat} (hr:0<r) (v:Nat) : natRangeCount b r v=b/r+if v%r<b%r then 1 else 0 :=
  natRangeClosedCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_modeq_auto_0c884883ada34103.exportedNegative b r v hr
end Peanlib.NatIntervalCountPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.count_modEq_card
  let t ← getConstInfo ``Peanlib.NatIntervalCountPort.count_modEq_card
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.count_modEq_card"
  let ax ← collectAxioms ``Peanlib.NatIntervalCountPort.count_modEq_card
  unless ax.isEmpty do throwError "Axioms in Nat.count_modEq_card: {ax}"
  logInfo "exact zero-axiom: Nat.count_modEq_card"
