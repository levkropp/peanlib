import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import Mathlib.Algebra.Field.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_2fef75f34acb : ∀ {a : Rat}, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero a → Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero (Peanlib.RatCoreBridge.rinv a) := by
  intro a h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (Peanlib.NNRatInverseSupport.nninv (⟨a,h⟩ : Peanlib.RatCoreBridge.NNQ))) (Peanlib.RatCoreBridge.nnden (Peanlib.NNRatInverseSupport.nninv (⟨a,h⟩ : Peanlib.RatCoreBridge.NNQ)))
  exact (Peanlib.RatOrderBridge.nnLeRaw Peanlib.RatCoreBridge.nnzero (Peanlib.NNRatInverseSupport.nninv (⟨a,h⟩ : Peanlib.RatCoreBridge.NNQ))).mpr certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_2fef75f34acb
