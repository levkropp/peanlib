import GraphSupport
import Arithmetic
import NNRatCoreSupport
import NNRatOrderSupport
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
import NNRatProductSupport
import NNRatDivisionSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_d2f857f24639 : ∀ {q : Rat} {n d : Int}, d≠0 → q=Peanlib.RatSignedNormalizeBridge.divSigned n d → ∃ c : Int, n=Int.mul c q.num ∧ d=Int.mul c (Int.ofNat q.den) := by
  intro q n d hd e
  have certificate := Replay.arithmetic 
  exact by
    have h := Peanlib.RatSignedNormalizeBridge.divScale n d hd
    have he := Peanlib.RatDivisionBridge.rdivInt certificate n d
    have h2 := congrArg (fun w : Rat => ∃ c : Int, n=Int.mul c w.num ∧ d=Int.mul c (Int.ofNat w.den)) (e.trans he.symm)
    exact h2.mpr (he.symm ▸ h)
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_d2f857f24639
