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
theorem exact_3300e3083aa2 : ∀ q : Rat, Int.lt q.num (Int.mul (Int.add (Rat.floor q) 1) (Int.ofNat q.den)) := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatFloorSupport.floorUpper certificate.2.1 certificate.2.2.2 q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_3300e3083aa2
