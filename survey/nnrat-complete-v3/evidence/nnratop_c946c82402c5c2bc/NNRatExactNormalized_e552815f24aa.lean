import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_e552815f24aa : ∀ (a b : Peanlib.RatCoreBridge.NNQ), Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatAdditionBridge.rsub Replay.arithmetic a.val b.val)=Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatAdditionBridge.rsub Replay.arithmetic a.val b.val) := by
  intro a b
  have certificate := Replay.arithmetic 
  exact rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_e552815f24aa
