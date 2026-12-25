import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Basic
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9bad578dbddd : ∀ (n : Nat) (h : 0<n), (⟨n,h⟩ : PNat) = (⟨n,h⟩ : PNat) := by
  intro n h
  have certificate := Replay.arithmetic n
  exact Subtype.eq certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_9bad578dbddd
