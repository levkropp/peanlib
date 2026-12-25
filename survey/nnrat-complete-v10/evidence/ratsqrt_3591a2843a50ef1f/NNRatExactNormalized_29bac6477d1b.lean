import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import NNRatDivisionExtras
import NNRatSignedAbsSupport
import RatSquareSupport
import RatSqrtSupport
import Mathlib.Data.Rat.Sqrt
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_29bac6477d1b : ∀ q : Rat, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero (Peanlib.RatSqrtSupport.rsqrt q) := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSqrtSupport.sqrtNonneg certificate.2.2.2 q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_29bac6477d1b
