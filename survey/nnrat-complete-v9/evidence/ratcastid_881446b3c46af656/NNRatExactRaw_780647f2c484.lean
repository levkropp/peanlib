import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import Mathlib.Data.Rat.Init
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_780647f2c484 : type_of% @Rat.cast_id := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos q.num) (Peanlib.RatOrderBridge.ineg q.num) q.den
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.RatOrderBridge.decode q.num).symm.trans ((congrArg (fun x : Nat => Peanis.Analysis.Difference.value x (Peanlib.RatOrderBridge.ineg q.num)) certificate.1).trans ((congrArg (Peanis.Analysis.Difference.value (Peanlib.RatOrderBridge.ipos q.num)) certificate.2.1).trans (Peanlib.RatOrderBridge.decode q.num)))) certificate.2.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_780647f2c484
