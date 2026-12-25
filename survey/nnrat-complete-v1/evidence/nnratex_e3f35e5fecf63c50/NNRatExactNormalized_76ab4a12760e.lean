import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_76ab4a12760e : ∀ (q : Peanlib.RatCoreBridge.NNQ), q.val=q.val := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt q).symm.trans ((congrArg Int.ofNat certificate.1).trans (Peanlib.RatCoreBridge.nnNumInt q))) certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_76ab4a12760e
