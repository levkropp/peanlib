import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_68f1de52f4d2 : ∀ (n : Nat), Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat n)=1 := by
  intro n
  have certificate := Replay.arithmetic 
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_68f1de52f4d2
