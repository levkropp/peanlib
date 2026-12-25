import IntIntervalCountRatSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalCountRatPort
open Peanlib.IntIntervalCount Peanlib.RatCoreBridge Peanlib.RatDivisionBridge Peanlib.NNRatCeilSupport
theorem Ioc_filter_modEq_card (a b:Int) {r:Int} (hr:0<r) (v:Int) : Int.ofNat (iocModCount a b r v)=max (Rat.floor (rdiv IntervalRatFloorReplay.arithmetic.1 (iRatSub b v) (rint r))-Rat.floor (rdiv IntervalRatFloorReplay.arithmetic.1 (iRatSub a v) (rint r))) 0 :=
  iocModRatExactCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_modeq_auto_0c884883ada34103.exportedNegative IntervalRatFloorReplay.arithmetic.1 IntervalRatFloorReplay.arithmetic.2.1 IntervalRatFloorReplay.arithmetic.2.2.1 a b hr v
end Peanlib.IntIntervalCountRatPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.Ioc_filter_modEq_card
  let t ← getConstInfo ``Peanlib.IntIntervalCountRatPort.Ioc_filter_modEq_card
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.Ioc_filter_modEq_card"
  let ax ← collectAxioms ``Peanlib.IntIntervalCountRatPort.Ioc_filter_modEq_card
  unless ax.isEmpty do throwError "Axioms in Int.Ioc_filter_modEq_card: {ax}"
  logInfo "exact zero-axiom: Int.Ioc_filter_modEq_card"
