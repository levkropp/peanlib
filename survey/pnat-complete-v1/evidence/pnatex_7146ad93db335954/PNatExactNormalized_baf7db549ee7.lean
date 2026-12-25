import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Basic
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_baf7db549ee7 : (⟨1,Nat.succ_pos 0⟩ : PNat) = (⟨1,Nat.succ_pos 0⟩ : PNat) := by
  have certificate := Replay.arithmetic 
  exact Subtype.eq certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_baf7db549ee7
