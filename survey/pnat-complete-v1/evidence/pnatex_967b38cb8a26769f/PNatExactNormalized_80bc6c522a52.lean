import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Basic
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_80bc6c522a52 : ∀ {m n : Nat} [im : @NeZero Nat ⟨0⟩ m] [in_ : @NeZero Nat ⟨0⟩ n], (⟨m,Nat.pos_of_ne_zero im.out⟩ : PNat) = (⟨n,Nat.pos_of_ne_zero in_.out⟩ : PNat) ↔ m=n := by
  intro m n im in_
  have certificate := Replay.arithmetic m n
  exact Iff.intro (fun h => certificate.mp (congrArg Subtype.val h)) (fun h => Subtype.eq (certificate.mpr h))
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_80bc6c522a52
