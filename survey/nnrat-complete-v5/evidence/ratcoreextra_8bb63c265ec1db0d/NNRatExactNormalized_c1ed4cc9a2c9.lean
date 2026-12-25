import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_c1ed4cc9a2c9 : ∀ {a b : Int}, Peanlib.RatCoreBridge.rint a=Peanlib.RatCoreBridge.rint b → a=b := by
  intro a b e
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos a) (Peanlib.RatOrderBridge.ineg a) (Peanlib.RatOrderBridge.ipos b) (Peanlib.RatOrderBridge.ineg b)
  exact by
    have h := congrArg Rat.num e
    have c := certificate ⟨congrArg Peanlib.RatOrderBridge.ipos h,congrArg Peanlib.RatOrderBridge.ineg h⟩
    exact (Peanlib.RatOrderBridge.decode a).symm.trans ((congrArg (fun x : Nat => Peanis.Analysis.Difference.value x (Peanlib.RatOrderBridge.ineg a)) c.1).trans ((congrArg (Peanis.Analysis.Difference.value (Peanlib.RatOrderBridge.ipos b)) c.2).trans (Peanlib.RatOrderBridge.decode b)))
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_c1ed4cc9a2c9
