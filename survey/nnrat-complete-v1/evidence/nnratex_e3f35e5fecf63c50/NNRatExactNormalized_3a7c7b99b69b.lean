import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_3a7c7b99b69b : ∀ (n : Nat), (Peanlib.RatCoreBridge.nnNat n)=(Peanlib.RatCoreBridge.nnNat n) := by
  intro n
  have certificate := Replay.arithmetic n 1
  exact Peanlib.RatCoreBridge.nnFields certificate.1 certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_3a7c7b99b69b
