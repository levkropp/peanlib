import Replay
import FinTableBase
import FinTableSupport
import NatSignedDigitExact
import Mathlib.Data.Nat.Digits.Lemmas
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_43d1513ad1e2 : ∀ l:List Nat, Peanlib.NatSignedDigitExact.horn (-1:Int) l=Peanlib.NatSignedDigitExact.alternate l := by
  intro l
  have certificate := Replay.exportedNegative
  exact Peanlib.NatSignedDigitExact.alternateIdentity certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_43d1513ad1e2
