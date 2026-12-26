import GraphSupport
import RatCFPriorArithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatDivisionSupport
import NNRatCeilSupport
import NNRatSignedAbsSupport
import RatIntQuotSupport
import RatFloorSupport
import RatFractSupport
import Mathlib.Data.Rat.Floor
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4c091710f721 : ∀ {q : Rat}, Peanlib.RatCoreBridge.rlt Peanlib.RatCoreBridge.rzero q → Int.lt (Peanlib.RatFractSupport.rfract RatCFPriorReplay.arithmetic.1 (Peanlib.RatCoreBridge.rinv q)).num q.num := by
  intro q h
  have certificate := RatCFPriorReplay.arithmetic 
  exact Peanlib.RatFractSupport.fractInvNumLt certificate.1 certificate.2.1.2.1 certificate.2.1.2.2.2 certificate.2.2 q h
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4c091710f721
