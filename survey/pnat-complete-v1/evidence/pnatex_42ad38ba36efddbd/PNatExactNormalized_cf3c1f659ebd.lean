import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Defs
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_cf3c1f659ebd : ∀ (m n : PNat), m.val≤n.val ↔ m.val≤n.val := by
  intro m n
  have certificate := Replay.arithmetic m.val n.val
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_cf3c1f659ebd
