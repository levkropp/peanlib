import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatCeilSupport
import Mathlib.Data.NNRat.Floor
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_3f363d1a9043 : ∀ (q : Peanlib.RatCoreBridge.NNQ), Int.ofNat (Peanlib.NNRatCeilSupport.rceil q.val).toNat = Peanlib.NNRatCeilSupport.rceil q.val := by
  intro q
  have certificate := Replay.arithmetic 
  exact (congrArg Int.ofNat (congrArg Int.toNat (Peanlib.NNRatCeilSupport.ceilRealize certificate q))).trans (Peanlib.NNRatCeilSupport.ceilRealize certificate q).symm
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_3f363d1a9043
