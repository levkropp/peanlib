import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatSignedNormalizeSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_5c0194eb7c38 : ∀ (n : Int) (d : Nat), Peanlib.RatSignedNormalizeBridge.normSigned n d=Peanlib.RatSignedNormalizeBridge.divSigned n (Int.ofNat d) := by
  intro n d
  have certificate := Replay.arithmetic n.natAbs d
  exact Peanlib.RatCoreBridge.ratFields (congrArg (fun _ : Nat => (Peanlib.RatSignedNormalizeBridge.normSigned n d).num) certificate.1) (congrArg (fun _ : Nat => (Peanlib.RatSignedNormalizeBridge.normSigned n d).den) certificate.2)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_5c0194eb7c38
