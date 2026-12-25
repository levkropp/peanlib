import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Algebra.Star.Rat
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_403379c054e2 : @TrivialStar Peanlib.RatCoreBridge.NNQ ⟨id⟩ := by
  have certificate := Replay.arithmetic 
  exact @TrivialStar.mk Peanlib.RatCoreBridge.NNQ ⟨id⟩ (fun q => let cert := certificate (Peanlib.RatCoreBridge.nnnum q) (Peanlib.RatCoreBridge.nnden q); Peanlib.RatCoreBridge.nnFields cert.1 cert.2)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_403379c054e2
