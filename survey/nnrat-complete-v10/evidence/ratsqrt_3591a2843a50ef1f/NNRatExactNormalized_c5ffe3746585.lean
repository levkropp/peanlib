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
theorem exact_c5ffe3746585 : ∀ n : Nat, (Peanlib.RatSqrtSupport.rsqrt (Peanlib.RatCoreBridge.rnat n))=Peanlib.RatCoreBridge.rnat (Nat.sqrt n) := by
  intro n
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSqrtSupport.sqrtIntCast certificate.2.2.1 (Int.ofNat n)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_c5ffe3746585
