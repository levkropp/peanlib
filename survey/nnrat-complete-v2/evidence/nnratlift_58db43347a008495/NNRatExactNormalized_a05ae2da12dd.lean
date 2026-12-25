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
theorem exact_a05ae2da12dd : ∀ (n : Nat), Peanlib.NNRatLiftSupport.nnTo (Peanlib.RatCoreBridge.nnNat n).val = (Peanlib.RatCoreBridge.nnNat n) := by
  intro n
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.reducedRealize (Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat n)) (Peanlib.RatCoreBridge.nnNat n).val.reduced)
  exact by
    apply Subtype.ext
    change Peanlib.NNRatLiftSupport.rmax (Peanlib.RatCoreBridge.nnNat n).val Peanlib.RatCoreBridge.rzero = (Peanlib.RatCoreBridge.nnNat n).val
    unfold Peanlib.NNRatLiftSupport.rmax
    split
    · rename_i h; have e := certificate ((Peanlib.RatOrderBridge.nnNonposRaw (Peanlib.RatCoreBridge.nnNat n)).mp h); exact congrArg Subtype.val (Peanlib.RatCoreBridge.nnZeroOfAbsDen e.1 e.2).symm
    · rfl
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_a05ae2da12dd
