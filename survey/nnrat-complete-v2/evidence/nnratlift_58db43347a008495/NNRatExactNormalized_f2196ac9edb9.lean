import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f2196ac9edb9 : ∀ (q : Peanlib.RatCoreBridge.NNQ), Peanlib.NNRatLiftSupport.nnTo q.val = q := by
  intro q
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q) q.val.reduced)
  exact by
    apply Subtype.ext
    change Peanlib.NNRatLiftSupport.rmax q.val Peanlib.RatCoreBridge.rzero = q.val
    unfold Peanlib.NNRatLiftSupport.rmax
    split
    · rename_i h; have e := certificate ((Peanlib.RatOrderBridge.nnNonposRaw q).mp h); exact congrArg Subtype.val (Peanlib.RatCoreBridge.nnZeroOfAbsDen e.1 e.2).symm
    · rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_f2196ac9edb9
