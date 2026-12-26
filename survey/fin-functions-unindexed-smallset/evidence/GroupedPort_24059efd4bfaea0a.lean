import Replay
import FinTableBase
import FinTableSupport
import SmallFinsetCard
import Mathlib.Data.Finset.Card
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_49f594b93023 : ∀ {α:Type u} {a b:α} [DecidableEq α],(Peanlib.SmallFinsetCard.pair a b).length=1∨(Peanlib.SmallFinsetCard.pair a b).length=2 := by
  intro α a b inst
  have certificate := Replay.exportedNegative
  exact Peanlib.SmallFinsetCard.pairOneTwo certificate a b

theorem exact_db1b7f969ba7 : ∀ {α:Type u} {a b:α} [DecidableEq α],(Peanlib.SmallFinsetCard.pair a b).length=2↔a≠b := by
  intro α a b inst
  have certificate := Replay.exportedNegative
  exact Peanlib.SmallFinsetCard.pairTwo certificate a b

theorem exact_86a1d0500bb2 : ∀ {α:Type u} {a b:α} [DecidableEq α],a≠b→(Peanlib.SmallFinsetCard.pair a b).length=2 := by
  intro α a b inst h
  have certificate := Replay.exportedNegative
  exact (Peanlib.SmallFinsetCard.pairTwo certificate a b).mpr h

theorem exact_0b213bdece20 : ∀ {α:Type u} {a b c:α} [DecidableEq α],(Peanlib.SmallFinsetCard.tri a b c).length=3↔a≠b∧a≠c∧b≠c := by
  intro α a b c inst
  have certificate := Replay.exportedNegative
  exact Peanlib.SmallFinsetCard.triEq certificate a b c
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_49f594b93023
#print axioms Peanlib.FinFunctionExact.exact_db1b7f969ba7
#print axioms Peanlib.FinFunctionExact.exact_86a1d0500bb2
#print axioms Peanlib.FinFunctionExact.exact_0b213bdece20
