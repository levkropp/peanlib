/- Evidence that "outside grammar" is not "outside arithmetic".
   The comparisons below are definitional and do not call the Mathlib lemmas
   being classified. They do not claim a PA certificate for the source theorem.
-/
import Mathlib.Data.Nat.Bits

namespace Peanlib.ScopeExamples

theorem div2_val (n : Nat) : (Nat.div2 n = n / 2) ↔ (n / 2 = n / 2) := Iff.rfl
theorem div2_zero : (Nat.div2 0 = 0) ↔ ((0 : Nat) / 2 = 0) := Iff.rfl
theorem div2_one : (Nat.div2 1 = 0) ↔ ((1 : Nat) / 2 = 0) := Iff.rfl
theorem div2_two : (Nat.div2 2 = 1) ↔ ((2 : Nat) / 2 = 1) := Iff.rfl

end Peanlib.ScopeExamples

#print axioms Peanlib.ScopeExamples.div2_val
#print axioms Peanlib.ScopeExamples.div2_zero
#print axioms Peanlib.ScopeExamples.div2_one
#print axioms Peanlib.ScopeExamples.div2_two