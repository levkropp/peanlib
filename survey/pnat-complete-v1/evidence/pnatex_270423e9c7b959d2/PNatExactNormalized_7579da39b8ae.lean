import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Basic
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7579da39b8ae : ∀ (m n : PNat), m.val*n.val=m.val*n.val := by
  intro m n
  have certificate := Replay.arithmetic m.val n.val
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_7579da39b8ae
