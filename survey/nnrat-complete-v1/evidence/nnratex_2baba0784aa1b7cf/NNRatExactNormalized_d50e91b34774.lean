import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d50e91b34774 : ∀ (n : Nat), Peanlib.RatCoreBridge.nnnum (Peanlib.RatCoreBridge.nnNat n)=n := by
  intro n
  have certificate := Replay.arithmetic n
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_d50e91b34774
