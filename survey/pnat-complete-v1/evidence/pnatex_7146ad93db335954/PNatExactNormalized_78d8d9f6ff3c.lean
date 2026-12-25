import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Defs
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_78d8d9f6ff3c : ∀ {h : 0<1}, (⟨1,h⟩ : PNat) = (⟨1,Nat.succ_pos 0⟩ : PNat) := by
  intro h
  have certificate := Replay.arithmetic 
  exact Subtype.eq certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_78d8d9f6ff3c
