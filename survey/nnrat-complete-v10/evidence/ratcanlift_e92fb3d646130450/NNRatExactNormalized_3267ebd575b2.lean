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
theorem exact_3267ebd575b2 : CanLift Rat Int Peanlib.RatCoreBridge.rint (fun q : Rat => q.den=1) := by
  have certificate := Replay.arithmetic 
  exact ⟨fun q h => ⟨q.num,Peanlib.RatCoreBridge.ratFields rfl (certificate q.den h).symm⟩⟩
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_3267ebd575b2
