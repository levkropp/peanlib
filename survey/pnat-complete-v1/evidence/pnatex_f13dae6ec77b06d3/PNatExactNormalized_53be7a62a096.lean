import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Order
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_53be7a62a096 : @NoMaxOrder PNat ⟨fun a b : PNat => a.val < b.val⟩ := by
  have certificate := Replay.arithmetic 
  exact ⟨fun a => by obtain ⟨b,hb,hab⟩ := certificate a.val; exact ⟨⟨b,Nat.lt_of_le_of_lt (Nat.zero_le a.val) hab⟩,hab⟩⟩
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_53be7a62a096
