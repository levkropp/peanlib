import GraphSupport
import Arithmetic
import PNatPrimeSupport
import Mathlib.Data.PNat.Prime
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4bacd400fc66 : Fact (Peanlib.PNatCompletePrime.MathlibView.prime 2) := by
  have certificate := Replay.arithmetic 
  exact ⟨Peanlib.PNatCompletePrime.boundedPrimeRealize 2 ⟨certificate.1,fun d _ => certificate.2 d⟩⟩
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_4bacd400fc66
