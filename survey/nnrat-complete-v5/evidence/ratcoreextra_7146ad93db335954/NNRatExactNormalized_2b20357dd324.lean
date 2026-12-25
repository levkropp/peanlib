import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_2b20357dd324 : (⟨Peanlib.RatCoreBridge.rzero.den, Peanlib.RatCoreBridge.denPos Peanlib.RatCoreBridge.rzero⟩ : {n : Nat // 0 < n})=(⟨1, Nat.succ_pos 0⟩ : {n : Nat // 0 < n}) := by
  have certificate := Replay.arithmetic 
  exact Subtype.ext certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_2b20357dd324
