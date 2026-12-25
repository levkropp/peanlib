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
theorem exact_49d76558bd92 : type_of% @Rat.mk'_num_den := by
  intro q
  have certificate := Replay.arithmetic q.num.natAbs q.den
  exact Peanlib.RatCoreBridge.ratFields (congrArg (fun _ : Nat => q.num) certificate.1) certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_49d76558bd92
