import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Basic
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_675d292e36a6 : @IsBotOneClass PNat ⟨fun a b : PNat => a.val ≤ b.val⟩ ⟨(⟨1,Nat.succ_pos 0⟩ : PNat)⟩ := by
  have certificate := Replay.arithmetic 
  exact ⟨fun a => certificate a.val a.property⟩
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_675d292e36a6
