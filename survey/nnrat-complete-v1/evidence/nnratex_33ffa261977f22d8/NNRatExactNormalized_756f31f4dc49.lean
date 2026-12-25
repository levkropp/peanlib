import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_756f31f4dc49 : ∀ (q : Peanlib.RatCoreBridge.NNQ), Nat.gcd (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)=1 := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) (Nat.gcd (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) q.val.reduced) (Peanlib.SubgraphSupport.gcdGraph (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)).1 (Peanlib.SubgraphSupport.gcdGraph (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q)).2.1
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_756f31f4dc49
