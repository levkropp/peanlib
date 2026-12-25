import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_235b5321aeb9 : ∀ (q : Rat) (h : Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero q), (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ).val=q := by
  intro q h
  have certificate := Replay.arithmetic (Peanlib.RatCoreBridge.nnnum (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)) q.den
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)).symm.trans ((congrArg Int.ofNat certificate.1).trans (Peanlib.RatCoreBridge.nnNumInt (⟨q,h⟩ : Peanlib.RatCoreBridge.NNQ)))) certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_235b5321aeb9
