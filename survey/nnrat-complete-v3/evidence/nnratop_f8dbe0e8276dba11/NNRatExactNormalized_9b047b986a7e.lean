import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import Mathlib.Algebra.Field.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
theorem exact_9b047b986a7e : ∀ (a b : Peanlib.RatCoreBridge.NNQ), (Peanlib.NNRatDivisionSupport.nndiv Replay.arithmetic a b).val = Peanlib.RatDivisionBridge.rdiv Replay.arithmetic a.val b.val := by
  intro a b
  have certificate := Replay.arithmetic 
  exact rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_9b047b986a7e
