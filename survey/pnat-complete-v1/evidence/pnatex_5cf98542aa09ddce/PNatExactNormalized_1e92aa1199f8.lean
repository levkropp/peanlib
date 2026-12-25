import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Basic
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1e92aa1199f8 : ∀ {m n : Nat} [im : @NeZero Nat ⟨0⟩ m] [in_ : @NeZero Nat ⟨0⟩ n], m<n ↔ m<n := by
  intro m n im in_
  have certificate := Replay.arithmetic m n
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_1e92aa1199f8
