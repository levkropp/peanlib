import Replay
import FinTableSupport
import FinPredicateSupport
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_eb8c4f72cfbd : ∀ {n : Nat} {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q], ∀ {i : Fin n} (hi : q i) (hpq : ∀ j≤i, q j→p j), Peanlib.FinFindClean.find p ⟨i,hpq i (Nat.le_refl _) hi⟩≤Peanlib.FinFindClean.find q ⟨i,hi⟩ := by
  intro n p q inst inst2 i hi hpq
  have certificate := Replay.exportedNegative
  exact Peanlib.FinPredicate.monoLe certificate p q i hi hpq
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_eb8c4f72cfbd
