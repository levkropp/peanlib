import NatIntervalCountSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.NatIntervalCountPort
open Peanlib.NatIntervalCount Peanlib.IntIntervalCount Peanlib.RatCoreBridge Peanlib.RatDivisionBridge Peanlib.NNRatCeilSupport
theorem count_modEq_card_eq_ceil (b:Nat) {r:Nat} (hr:0<r) (v:Nat) : Int.ofNat (natRangeCount b r v)=rceil (rdiv IntervalRatFloorReplay.arithmetic.1 (iRatSub (Int.ofNat b) (Int.ofNat (v%r))) (rnat r)) :=
  natRangeRatCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_modeq_auto_0c884883ada34103.exportedNegative IntervalRatFloorReplay.arithmetic.1 IntervalRatFloorReplay.arithmetic.2.1 IntervalRatFloorReplay.arithmetic.2.2.1 b hr v
end Peanlib.NatIntervalCountPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.count_modEq_card_eq_ceil
  let t ← getConstInfo ``Peanlib.NatIntervalCountPort.count_modEq_card_eq_ceil
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.count_modEq_card_eq_ceil"
  let ax ← collectAxioms ``Peanlib.NatIntervalCountPort.count_modEq_card_eq_ceil
  unless ax.isEmpty do throwError "Axioms in Nat.count_modEq_card_eq_ceil: {ax}"
  logInfo "exact zero-axiom: Nat.count_modEq_card_eq_ceil"
