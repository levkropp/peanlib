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
theorem exact_3d4594d09082 : type_of% @Rat.num_neg_eq_neg_num := by
  intro q
  have certificate := Replay.arithmetic q.num.natAbs
  exact congrArg (fun _ : Nat => Int.neg q.num) certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_3d4594d09082
