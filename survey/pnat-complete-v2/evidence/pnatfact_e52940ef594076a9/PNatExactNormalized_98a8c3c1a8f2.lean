import GraphSupport
import Arithmetic
import PNatPrimeSupport
import Mathlib.Data.PNat.Prime
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_98a8c3c1a8f2 : Fact (Peanlib.PNatCompletePrime.MathlibView.prime 5) := by
  have certificate := Replay.arithmetic 
  exact ⟨Peanlib.PNatCompletePrime.boundedPrimeRealize 5 ⟨certificate.1,fun d _ => certificate.2 d⟩⟩
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_98a8c3c1a8f2
