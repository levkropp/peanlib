import IntBitExtSupport
import ExtReplay_8023228f2c6e6f69
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits

theorem sbitreview_or_pointwise : ∀ (a b:Int), cleanIBitwise or a b=cleanILor a b :=
  cleanOrPointwiseEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_parity_auto_b08834f2b77d044a.exportedNegative
theorem sbitreview_or_function_iff : Int.bitwise or=Int.lor ↔ (∀ (a b:Int), cleanIBitwise or a b=cleanILor a b) := by
  constructor
  · intro h a b
    with_unfolding_all exact congrFun (congrFun h a) b
  · intro h
    funext a b
    with_unfolding_all exact h a b

theorem sbitreview_and_pointwise : ∀ (a b:Int), cleanIBitwise and a b=cleanILand a b :=
  cleanAndPointwiseEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_parity_auto_b08834f2b77d044a.exportedNegative
theorem sbitreview_and_function_iff : Int.bitwise and=Int.land ↔ (∀ (a b:Int), cleanIBitwise and a b=cleanILand a b) := by
  constructor
  · intro h a b
    with_unfolding_all exact congrFun (congrFun h a) b
  · intro h
    funext a b
    with_unfolding_all exact h a b

theorem sbitreview_diff_pointwise : ∀ (a b:Int), cleanIBitwise (fun x y=>x&&!y) a b=cleanILdiff a b :=
  cleanDiffPointwiseEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_parity_auto_b08834f2b77d044a.exportedNegative
theorem sbitreview_diff_function_iff : Int.bitwise (fun x y=>x&&!y)=Int.ldiff ↔ (∀ (a b:Int), cleanIBitwise (fun x y=>x&&!y) a b=cleanILdiff a b) := by
  constructor
  · intro h a b
    with_unfolding_all exact congrFun (congrFun h a) b
  · intro h
    funext a b
    with_unfolding_all exact h a b

theorem sbitreview_xor_pointwise : ∀ (a b:Int), cleanIBitwise xor a b=cleanIXor a b :=
  cleanXorPointwiseEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_parity_auto_b08834f2b77d044a.exportedNegative
theorem sbitreview_xor_function_iff : Int.bitwise xor=Int.xor ↔ (∀ (a b:Int), cleanIBitwise xor a b=cleanIXor a b) := by
  constructor
  · intro h a b
    with_unfolding_all exact congrFun (congrFun h a) b
  · intro h
    funext a b
    with_unfolding_all exact h a b

end Peanlib.SignedBits
#print axioms Peanlib.SignedBits.sbitreview_or_pointwise
#print axioms Peanlib.SignedBits.sbitreview_or_function_iff
#print axioms Peanlib.SignedBits.sbitreview_and_pointwise
#print axioms Peanlib.SignedBits.sbitreview_and_function_iff
#print axioms Peanlib.SignedBits.sbitreview_diff_pointwise
#print axioms Peanlib.SignedBits.sbitreview_diff_function_iff
#print axioms Peanlib.SignedBits.sbitreview_xor_pointwise
#print axioms Peanlib.SignedBits.sbitreview_xor_function_iff

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (s,b,p) in [
      (`Int.bitwise_or,`Peanlib.SignedBits.sbitreview_or_function_iff,`Peanlib.SignedBits.sbitreview_or_pointwise),
      (`Int.bitwise_and,`Peanlib.SignedBits.sbitreview_and_function_iff,`Peanlib.SignedBits.sbitreview_and_pointwise),
      (`Int.bitwise_diff,`Peanlib.SignedBits.sbitreview_diff_function_iff,`Peanlib.SignedBits.sbitreview_diff_pointwise),
      (`Int.bitwise_xor,`Peanlib.SignedBits.sbitreview_xor_function_iff,`Peanlib.SignedBits.sbitreview_xor_pointwise)] do
    let some (.thmInfo raw) := env.find? s | throwError "source missing"
    let some (.thmInfo bridge) := env.find? b | throwError "bridge missing"
    let some (.thmInfo theoremPt) := env.find? p | throwError "pointwise proof missing"
    let .ok true := Kernel.isDefEq env {} raw.type bridge.type.getAppArgs[0]! | throwError "raw source is not exact left of equivalence"
    let .ok true := Kernel.isDefEq env {} theoremPt.type bridge.type.getAppArgs[1]! | throwError "pointwise theorem is not exact right of equivalence"
    unless (← collectAxioms p).isEmpty do throwError "pointwise theorem contains axioms"
    unless (← collectAxioms b)==#[`propext,`Quot.sound] do throwError "unexpected equivalence axioms"
    if bridge.value.getUsedConstants.contains s || theoremPt.value.getUsedConstants.contains s then throwError "source theorem used as proof"
    unless theoremPt.value.getUsedConstants.contains `Replay_divext_auto_8023228f2c6e6f69.exportedNegative do throwError "split certificate missing"
    unless theoremPt.value.getUsedConstants.contains `Replay_parity_auto_b08834f2b77d044a.exportedNegative do throwError "parity certificate missing"
    logInfo m!"reviewed PA pointwise zero-axiom with kernel exact source equivalence [propext, Quot.sound]: {s}"
