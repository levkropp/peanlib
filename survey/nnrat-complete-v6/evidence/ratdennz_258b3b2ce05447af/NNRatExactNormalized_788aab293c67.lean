import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import Mathlib.Data.Rat.Defs
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_788aab293c67 : ∀ {q : Rat} {n d : Int}, q≠Peanlib.RatCoreBridge.rzero → q=Peanlib.RatSignedNormalizeBridge.divSigned n d → d≠0 := by
  intro q n d h e
  have certificate := Replay.arithmetic q.num.natAbs d.natAbs
  exact fun hd => certificate (fun e0 => by
    have dz := Peanlib.RatCoreBridge.natAbsZero e0
    have qz := e.trans ((congrArg (Peanlib.RatSignedNormalizeBridge.divSigned n) dz).trans (Peanlib.RatSignedNormalizeBridge.divZero n))
    exact congrArg (fun x : Rat => x.num.natAbs) qz) (fun e0 => h (Peanlib.RatDivisionBridge.ratZeroByNum (Peanlib.RatCoreBridge.natAbsZero e0))) (congrArg Int.natAbs hd)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_788aab293c67
