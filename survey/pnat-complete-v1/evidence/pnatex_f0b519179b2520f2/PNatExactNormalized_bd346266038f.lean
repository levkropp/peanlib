import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Order
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_bd346266038f : ∀ (a : PNat), (⟨a.val+1,Nat.succ_pos _⟩ : PNat) = (⟨a.val+1,Nat.succ_pos _⟩ : PNat) := by
  intro a
  have certificate := Replay.arithmetic a.val
  exact Subtype.eq certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_bd346266038f
