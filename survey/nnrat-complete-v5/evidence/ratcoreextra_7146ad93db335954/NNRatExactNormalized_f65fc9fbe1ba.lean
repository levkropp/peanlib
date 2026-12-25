import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_f65fc9fbe1ba : Peanlib.RatCoreBridge.rone.num=Int.ofNat 1 := by
  have certificate := Replay.arithmetic 
  exact congrArg Int.ofNat certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_f65fc9fbe1ba
