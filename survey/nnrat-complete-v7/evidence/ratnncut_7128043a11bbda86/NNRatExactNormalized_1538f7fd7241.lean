import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import RatToNNCutSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_1538f7fd7241 : ∀ {p q : Rat}, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero q → (Peanlib.RatOrderBridge.nnlt (Peanlib.NNRatLiftSupport.nnTo q) (Peanlib.NNRatLiftSupport.nnTo p) ↔ Peanlib.RatCoreBridge.rlt q p) := by
  intro p q h
  have certificate := Replay.arithmetic 
  exact Peanlib.RatToNNCutSupport.toLtToNonneg certificate p q h
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_1538f7fd7241
