import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatSignedAbsSupport
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_30c662ea7a83 : ∀ q : Rat, (Peanlib.NNRatSignedAbsSupport.rabs q).den=q.den := by
  intro q
  have certificate := Replay.arithmetic 
  exact (Peanlib.NNRatSignedAbsSupport.absFields certificate q).2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_30c662ea7a83
