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
theorem exact_63585e9d64dd : ∀ {p : Rat} {q : Peanlib.RatCoreBridge.NNQ}, Peanlib.RatOrderBridge.nnlt q (Peanlib.NNRatLiftSupport.nnTo p) ↔ Peanlib.RatCoreBridge.rlt q.val p := by
  intro p q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatToNNCutSupport.ltTo certificate p q
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_63585e9d64dd
