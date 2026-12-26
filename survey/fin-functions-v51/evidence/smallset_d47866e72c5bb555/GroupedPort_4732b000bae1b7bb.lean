import Replay
import FinTableBase
import FinTableSupport
import SmallFinsetCard
import Mathlib.Data.Finset.Card
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e7e324fabd97 : ∀ {α:Type u} [DecidableEq α] {a b:α},(Peanlib.SmallFinsetCard.pair a b).length≤2 := by
  intro α inst a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SmallFinsetCard.pairBound certificate a b

theorem exact_e22fe9883bfb : ∀ {α:Type u} [DecidableEq α] {a b c:α},(Peanlib.SmallFinsetCard.tri a b c).length≤3 := by
  intro α inst a b c
  have certificate := Replay.exportedNegative
  exact Peanlib.SmallFinsetCard.triBound certificate a b c

theorem exact_cc6bcb3e8770 : ∀ {α:Type u} [DecidableEq α] {a b c d:α},(Peanlib.SmallFinsetCard.quad a b c d).length≤4 := by
  intro α inst a b c d
  have certificate := Replay.exportedNegative
  exact Peanlib.SmallFinsetCard.quadBound certificate a b c d

theorem exact_9de184222e87 : ∀ {α:Type u} [DecidableEq α] {a b c d e:α},(Peanlib.SmallFinsetCard.quint a b c d e).length≤5 := by
  intro α inst a b c d e
  have certificate := Replay.exportedNegative
  exact Peanlib.SmallFinsetCard.quintBound certificate a b c d e

theorem exact_ccb5142e14e5 : ∀ {α:Type u} [DecidableEq α] {a b c d e f:α},(Peanlib.SmallFinsetCard.sext a b c d e f).length≤6 := by
  intro α inst a b c d e f
  have certificate := Replay.exportedNegative
  exact Peanlib.SmallFinsetCard.sextBound certificate a b c d e f
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e7e324fabd97
#print axioms Peanlib.FinFunctionExact.exact_e22fe9883bfb
#print axioms Peanlib.FinFunctionExact.exact_cc6bcb3e8770
#print axioms Peanlib.FinFunctionExact.exact_9de184222e87
#print axioms Peanlib.FinFunctionExact.exact_ccb5142e14e5
