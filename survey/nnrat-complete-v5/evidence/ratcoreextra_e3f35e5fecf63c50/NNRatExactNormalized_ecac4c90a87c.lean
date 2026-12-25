import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_ecac4c90a87c : ∀ n : Int, Peanlib.RatCoreBridge.rint n = Peanlib.RatCoreBridge.rint n := by
  intro n
  have certificate := Replay.arithmetic n.natAbs 1
  exact Peanlib.RatCoreBridge.ratFields (congrArg (fun _ : Nat => n) certificate.1) certificate.2
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_ecac4c90a87c
