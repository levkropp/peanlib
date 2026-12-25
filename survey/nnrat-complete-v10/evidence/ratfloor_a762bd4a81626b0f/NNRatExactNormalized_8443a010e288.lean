import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatDivisionSupport
import NNRatCeilSupport
import RatIntQuotSupport
import RatFloorSupport
import Mathlib.Data.Rat.Floor
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_8443a010e288 : ∀ q : Rat, Peanlib.NNRatCeilSupport.rceil q=Int.neg (Int.ediv (Int.neg q.num) (Int.ofNat q.den)) := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatFloorSupport.ceilDef certificate.2.1 q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_8443a010e288
