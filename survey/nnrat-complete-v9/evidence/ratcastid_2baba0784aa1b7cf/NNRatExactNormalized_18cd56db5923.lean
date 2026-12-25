import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.Rat.Init
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_18cd56db5923 : ∀ (q : Rat) (h : Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero q), Peanlib.RatCoreBridge.nnnum (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)=q.num.natAbs := by
  intro q h
  have certificate := Replay.arithmetic q.num.natAbs
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_18cd56db5923
