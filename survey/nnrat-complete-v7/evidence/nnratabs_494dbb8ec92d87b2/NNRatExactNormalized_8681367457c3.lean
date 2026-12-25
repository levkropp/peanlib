import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatLiftSupport
import NNRatSignedNormalizeSupport
import NNRatSignedAbsSupport
import Mathlib.Data.NNRat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_8681367457c3 : ∀ q : Rat, Peanlib.NNRatSignedAbsSupport.rabs q=Peanlib.NNRatSignedAbsSupport.rabs q := by
  intro q
  have certificate := Replay.arithmetic 
  exact Peanlib.RatCoreBridge.ratFields ((Peanlib.NNRatSignedAbsSupport.absFields certificate q).1.trans (Peanlib.NNRatSignedAbsSupport.absFields certificate q).1.symm) ((Peanlib.NNRatSignedAbsSupport.absFields certificate q).2.trans (Peanlib.NNRatSignedAbsSupport.absFields certificate q).2.symm)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_8681367457c3
