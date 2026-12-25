import NatIntervalCountSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.NatIntervalCountPort
open Peanlib.NatIntervalCount Peanlib.IntIntervalCount Peanlib.RatCoreBridge Peanlib.RatDivisionBridge Peanlib.NNRatCeilSupport
theorem Ico_filter_modEq_card (a b:Nat) {r:Nat} (hr:0<r) (v:Nat) : Int.ofNat (natIcoCount a b r v)=max (rceil (rdiv IntervalRatFloorReplay.arithmetic.1 (iRatSub (Int.ofNat b) (Int.ofNat v)) (rnat r))-rceil (rdiv IntervalRatFloorReplay.arithmetic.1 (iRatSub (Int.ofNat a) (Int.ofNat v)) (rnat r))) 0 :=
  natIcoRatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_modeq_auto_0c884883ada34103.exportedNegative IntervalRatFloorReplay.arithmetic.1 IntervalRatFloorReplay.arithmetic.2.1 IntervalRatFloorReplay.arithmetic.2.2.1 a b hr v
end Peanlib.NatIntervalCountPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.Ico_filter_modEq_card
  let t ← getConstInfo ``Peanlib.NatIntervalCountPort.Ico_filter_modEq_card
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.Ico_filter_modEq_card"
  let ax ← collectAxioms ``Peanlib.NatIntervalCountPort.Ico_filter_modEq_card
  unless ax.isEmpty do throwError "Axioms in Nat.Ico_filter_modEq_card: {ax}"
  logInfo "exact zero-axiom: Nat.Ico_filter_modEq_card"
