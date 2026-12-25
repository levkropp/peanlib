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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_4cc3eded6aab : ∀ {a b : Rat}, Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero a → Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero b → Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic a b) := by
  intro a b ha hb
  have certificate := Replay.arithmetic 
  exact (Peanlib.NNRatDivisionSupport.nndiv certificate (⟨a,ha⟩ : Peanlib.RatCoreBridge.NNQ) (⟨b,hb⟩ : Peanlib.RatCoreBridge.NNQ)).property
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4cc3eded6aab
