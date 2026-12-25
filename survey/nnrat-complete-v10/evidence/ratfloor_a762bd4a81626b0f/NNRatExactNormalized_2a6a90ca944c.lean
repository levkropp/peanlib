import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatAdditionSupport
import NNRatDivisionSupport
import NNRatCeilSupport
import RatIntQuotSupport
import RatFloorSupport
import Mathlib.Data.Rat.Floor
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_2a6a90ca944c : ∀ (n : Nat) (d : Nat), Peanlib.NNRatCeilSupport.rceil (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatCoreBridge.rint (Int.ofNat n)) (Peanlib.RatCoreBridge.rnat d))=Int.neg (Int.ediv (Int.neg (Int.ofNat n)) (Int.ofNat d)) := by
  intro n d
  have certificate := Replay.arithmetic 
  exact Peanlib.RatFloorSupport.ceilDiv certificate.1 certificate.2.1 certificate.2.2.1 (Int.ofNat n) d
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_2a6a90ca944c
