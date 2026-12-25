import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4ac8a46dc455 : ∀ {n : Nat} {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q], ∀ {i:Fin n} (hi:p i) (hpq:∀ j≤i, p j↔q j), Peanlib.FinFindClean.find p ⟨i,hi⟩=Peanlib.FinFindClean.find q ⟨i,(hpq i (Nat.le_refl _)).mp hi⟩ := by
  intro n p q inst inst2 i hi hpq
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.congrLe certificate p q i hi hpq
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4ac8a46dc455
