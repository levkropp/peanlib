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
theorem exact_0a87a7a38711 : ∀ {a : Int}, Peanlib.RatCoreBridge.rint a=Peanlib.RatCoreBridge.rone ↔ a=1 := by
  intro a
  have certificate := Replay.arithmetic (Peanlib.RatOrderBridge.ipos a) (Peanlib.RatOrderBridge.ineg a)
  exact Iff.intro (fun e => by
    have h := congrArg Rat.num e
    have c := certificate.mp ⟨congrArg Peanlib.RatOrderBridge.ipos h,congrArg Peanlib.RatOrderBridge.ineg h⟩
    exact (Peanlib.RatOrderBridge.decode a).symm.trans ((congrArg (fun x : Nat => Peanis.Analysis.Difference.value x (Peanlib.RatOrderBridge.ineg a)) c.1).trans ((congrArg (Peanis.Analysis.Difference.value (Peanlib.RatOrderBridge.ipos (1 : Int))) c.2).trans (Peanlib.RatOrderBridge.decode (1 : Int))))) (fun e => by
    have c := certificate.mpr ⟨congrArg Peanlib.RatOrderBridge.ipos e,congrArg Peanlib.RatOrderBridge.ineg e⟩
    exact Peanlib.RatCoreBridge.ratFields ((Peanlib.RatOrderBridge.decode a).symm.trans ((congrArg (fun x : Nat => Peanis.Analysis.Difference.value x (Peanlib.RatOrderBridge.ineg a)) c.1).trans ((congrArg (Peanis.Analysis.Difference.value (Peanlib.RatOrderBridge.ipos (1 : Int))) c.2).trans (Peanlib.RatOrderBridge.decode (1 : Int))))) rfl)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_0a87a7a38711
