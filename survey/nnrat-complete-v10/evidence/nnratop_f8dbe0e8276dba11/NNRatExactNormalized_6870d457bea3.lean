import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import RatIntQuotSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_6870d457bea3 : ∀ n : Nat, Peanlib.RatCoreBridge.rnat (Nat.div n n)=Peanlib.RatDivisionBridge.rdiv Replay.arithmetic (Peanlib.RatCoreBridge.rnat n) (Peanlib.RatCoreBridge.rnat n) := by
  intro n
  have certificate := Replay.arithmetic 
  exact Peanlib.RatIntQuotSupport.castNatDivExact certificate n n ⟨1,(Nat.mul_one n).symm⟩
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_6870d457bea3
