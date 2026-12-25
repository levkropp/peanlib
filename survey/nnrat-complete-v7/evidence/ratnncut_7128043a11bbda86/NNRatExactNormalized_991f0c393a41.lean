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
theorem exact_991f0c393a41 : ∀ {p : Rat} {q : Peanlib.RatCoreBridge.NNQ}, Peanlib.RatOrderBridge.nnlt Peanlib.RatCoreBridge.nnzero q → (Peanlib.RatOrderBridge.nnle q (Peanlib.NNRatLiftSupport.nnTo p) ↔ Peanlib.RatCoreBridge.rle q.val p) := by
  intro p q h
  have certificate := Replay.arithmetic 
  exact Peanlib.RatToNNCutSupport.leToPos certificate p q h
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_991f0c393a41
