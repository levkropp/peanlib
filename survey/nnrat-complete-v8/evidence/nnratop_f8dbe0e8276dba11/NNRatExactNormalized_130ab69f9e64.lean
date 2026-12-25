import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import RatIntQuotSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_130ab69f9e64 : ∀ (a b : Int), b ∣ a → Peanlib.RatCoreBridge.rint (Int.ediv a b)=Peanlib.RatDivisionBridge.rdiv Replay.arithmetic (Peanlib.RatCoreBridge.rint a) (Peanlib.RatCoreBridge.rint b) := by
  intro a b h
  have certificate := Replay.arithmetic 
  exact Peanlib.RatIntQuotSupport.castDivExact certificate a b h
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_130ab69f9e64
