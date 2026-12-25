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
theorem exact_bcf3ec0554cb : ∀ n : Int, Peanlib.RatCoreBridge.rint (Int.ediv n n)=Peanlib.RatDivisionBridge.rdiv Replay.arithmetic (Peanlib.RatCoreBridge.rint n) (Peanlib.RatCoreBridge.rint n) := by
  intro n
  have certificate := Replay.arithmetic 
  exact Peanlib.RatIntQuotSupport.castDivExact certificate n n ⟨1,(Peanlib.RatSignedNormalizeBridge.intMulOne n).symm⟩
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_bcf3ec0554cb
