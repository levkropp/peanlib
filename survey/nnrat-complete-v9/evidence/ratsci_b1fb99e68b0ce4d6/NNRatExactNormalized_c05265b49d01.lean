import GraphSupport
import Replay
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatDivisionSupport
import NNRatDivisionExtras
import RatPowerSupport
import RatScientificSupport
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_c05265b49d01 : ∀ (m : Nat) (s : Bool) (e : Nat), Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero (Peanlib.RatScientificSupport.rsci Replay.exportedNegative m s e) := by
  intro m s e
  have certificate := Replay.exportedNegative 
  exact Peanlib.RatScientificSupport.sciNonneg certificate m s e
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_c05265b49d01
