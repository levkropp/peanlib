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
theorem exact_d2ef6c6a141a : ∀ {q : Rat} {p : Peanlib.RatCoreBridge.NNQ}, Peanlib.RatOrderBridge.nnle (Peanlib.NNRatLiftSupport.nnTo q) p ↔ Peanlib.RatCoreBridge.rle q p.val := by
  intro q p
  have certificate := Replay.arithmetic 
  exact Peanlib.RatToNNCutSupport.toLe certificate q p
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_d2ef6c6a141a
