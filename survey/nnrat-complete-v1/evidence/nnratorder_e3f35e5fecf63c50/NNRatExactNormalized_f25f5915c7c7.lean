import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f25f5915c7c7 : CanLift Rat Peanlib.RatCoreBridge.NNQ (fun q : Peanlib.RatCoreBridge.NNQ => q.val) (fun q : Rat => Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero q) := by
  have certificate := Replay.arithmetic 
  exact ⟨fun q h => let y : Peanlib.RatCoreBridge.NNQ := ⟨q,h⟩; let cert := certificate (Peanlib.RatCoreBridge.nnnum y) (Peanlib.RatCoreBridge.nnden y); ⟨y,Peanlib.RatCoreBridge.ratFields ((Peanlib.RatCoreBridge.nnNumInt y).symm.trans ((congrArg Int.ofNat cert.1).trans (Peanlib.RatCoreBridge.nnNumInt y))) cert.2⟩⟩
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_f25f5915c7c7
