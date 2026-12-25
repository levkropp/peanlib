import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2c5c1a0e46b4 : ∀ (n : Nat) [inst : n.AtLeastTwo], Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat n)=n := by
  intro n inst
  have certificate := Replay.arithmetic n
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_2c5c1a0e46b4
