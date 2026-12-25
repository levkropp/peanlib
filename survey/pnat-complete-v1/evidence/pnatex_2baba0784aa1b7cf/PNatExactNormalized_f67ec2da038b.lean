import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Basic
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f67ec2da038b : ∀ (n : Nat) [inst : @NeZero Nat ⟨0⟩ n], n=n := by
  intro n inst
  have certificate := Replay.arithmetic n
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_f67ec2da038b
