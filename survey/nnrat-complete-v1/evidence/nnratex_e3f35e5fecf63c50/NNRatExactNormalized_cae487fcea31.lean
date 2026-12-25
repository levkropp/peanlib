import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_cae487fcea31 : ∀ (n : Nat), (Peanlib.RatCoreBridge.nnNat n).val=Peanlib.RatCoreBridge.rnat n := by
  intro n
  have certificate := Replay.arithmetic n 1
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt (Peanlib.RatCoreBridge.nnNat n)).symm.trans ((congrArg Int.ofNat certificate.1).trans (Peanlib.RatCoreBridge.nnNumInt (Peanlib.RatCoreBridge.nnNat n)))) certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_cae487fcea31
