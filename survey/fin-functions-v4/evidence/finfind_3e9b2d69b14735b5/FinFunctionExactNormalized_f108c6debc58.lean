import Replay
import FinTableSupport
import FinPredicateSupport
import FinOptionPredicate
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f108c6debc58 : ∀ {n:Nat} {p:Fin n→Prop} [DecidablePred p], Peanlib.FinOptionFind.find (fun i=>decide (p i))=@dite (Option (Fin n)) (∃i,p i) (Peanlib.FinDecision.existsFin p) (fun h=>some (Peanlib.FinFindClean.find p h)) (fun _=>none) := by
  intro n p inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOptionPredicate.decideDite certificate p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f108c6debc58
