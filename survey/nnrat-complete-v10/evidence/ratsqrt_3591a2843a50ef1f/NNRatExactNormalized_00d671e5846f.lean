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
theorem exact_00d671e5846f : ∀ z : Int, (Peanlib.RatSqrtSupport.rsqrt (Peanlib.RatCoreBridge.rint z))=Peanlib.RatCoreBridge.rint (Int.ofNat (Nat.sqrt z.toNat)) := by
  intro z
  have certificate := Replay.arithmetic 
  exact Peanlib.RatSqrtSupport.sqrtIntCast certificate.2.2.1 z
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_00d671e5846f
