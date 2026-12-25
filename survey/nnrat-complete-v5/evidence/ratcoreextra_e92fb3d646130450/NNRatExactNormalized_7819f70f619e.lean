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
theorem exact_7819f70f619e : ∀ {q : Rat}, q.isInt=true → q=Peanlib.RatCoreBridge.rint q.num := by
  intro q h
  have certificate := Replay.arithmetic q.den (by
    change (q.den == 1) = true at h
    cases e : q.den with
    | zero => exact False.elim (Bool.noConfusion ((congrArg (fun x : Nat => (x == 1) = true) e) ▸ h))
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (Bool.noConfusion ((congrArg (fun x : Nat => (x == 1) = true) e) ▸ h)))
  exact Peanlib.RatCoreBridge.ratFields rfl certificate
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_7819f70f619e
