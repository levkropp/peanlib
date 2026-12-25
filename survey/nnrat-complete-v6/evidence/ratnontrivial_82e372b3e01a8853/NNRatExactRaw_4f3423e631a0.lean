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
theorem exact_4f3423e631a0 : type_of% @Rat.nontrivial := by
  have certificate := Replay.arithmetic 
  exact ⟨⟨Peanlib.RatCoreBridge.rzero,Peanlib.RatCoreBridge.rone,fun e => certificate (congrArg (fun q : Rat => q.num.natAbs) e)⟩⟩
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4f3423e631a0
