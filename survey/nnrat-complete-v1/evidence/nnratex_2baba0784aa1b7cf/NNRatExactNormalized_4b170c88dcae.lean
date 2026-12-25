import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4b170c88dcae : ∀ (q : Peanlib.RatCoreBridge.NNQ), q.val.num = Int.ofNat (Peanlib.RatCoreBridge.nnnum q) := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q)
  exact (Peanlib.RatCoreBridge.nnNumInt q).symm.trans (congrArg Int.ofNat certificate)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_4b170c88dcae
