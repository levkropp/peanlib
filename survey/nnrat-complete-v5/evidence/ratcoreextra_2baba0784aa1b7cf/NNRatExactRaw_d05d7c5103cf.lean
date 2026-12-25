import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_d05d7c5103cf : type_of% @Rat.coe_pnatDen := by
  intro q
  have certificate := Replay.arithmetic q.den
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_d05d7c5103cf
