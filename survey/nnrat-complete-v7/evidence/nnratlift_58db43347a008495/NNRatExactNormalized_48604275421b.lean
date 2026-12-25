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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_48604275421b : Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatCoreBridge.nnzero).val=(Peanlib.RatCoreBridge.nnzero) := by
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnzero)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnzero)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnzero)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnzero)) (Peanlib.RatCoreBridge.nnzero).val.reduced)
  exact by
    apply Subtype.ext
    change Peanlib.NNRatLiftSupport.rmax (Peanlib.RatCoreBridge.nnzero).val Peanlib.RatCoreBridge.rzero = (Peanlib.RatCoreBridge.nnzero).val
    unfold Peanlib.NNRatLiftSupport.rmax
    split
    · rename_i h; have e := certificate ((Peanlib.RatOrderBridge.nnNonposRaw (Peanlib.RatCoreBridge.nnzero)).mp h); exact congrArg Subtype.val (Peanlib.RatCoreBridge.nnZeroOfAbsDen e.1 e.2).symm
    · rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_48604275421b
