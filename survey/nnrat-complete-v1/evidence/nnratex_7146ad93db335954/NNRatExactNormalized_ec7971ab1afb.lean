import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ec7971ab1afb : ∀ (n : Nat) [inst : n.AtLeastTwo], Peanlib.RatCoreBridge.nnden (Peanlib.RatCoreBridge.nnNat n)=1 := by
  intro n inst
  have certificate := Replay.arithmetic 
  exact certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_ec7971ab1afb
