import Replay
import FinTableBase
import FinTableSupport
import SumBasicExact
import SumRelationExact
import Mathlib.Data.Sum.Order
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_0cb861f852ad : type_of% @Sum.LiftRel.refl := by
  intro α β r s inst1 inst2 x
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.liftRefl certificate r s x

theorem exact_5f944648ab28 : type_of% @Sum.LiftRel.trans := by
  intro α β r s inst1 inst2 x y z h g
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.liftTrans certificate r s h g

theorem exact_456c6992a118 : type_of% @Sum.inl_le_inl_iff := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.liftLeftIff certificate a b

theorem exact_3c66279c1a78 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] {a b:α}, Sum.Lex (·≤·) (·≤·) (.inl a:α⊕β) (.inl b) ↔ a ≤ b := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.lexLeftIff certificate a b

theorem exact_e1f10a2268dd : type_of% @Sum.inr_le_inr_iff := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.liftRightIff certificate a b

theorem exact_a3efdb040585 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] {a b:β}, Sum.Lex (·≤·) (·≤·) (.inr a:α⊕β) (.inr b) ↔ a ≤ b := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.lexRightIff certificate a b

theorem exact_20c889b853a8 : type_of% @Sum.inl_lt_inl_iff := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.liftLeftIff certificate a b

theorem exact_7c264170b50a : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {a b:α}, Sum.Lex (·<·) (·<·) (.inl a:α⊕β) (.inl b) ↔ a < b := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.lexLeftIff certificate a b

theorem exact_503dc6b642de : type_of% @Sum.inr_lt_inr_iff := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.liftRightIff certificate a b

theorem exact_ef63cba42d8d : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {a b:β}, Sum.Lex (·<·) (·<·) (.inr a:α⊕β) (.inr b) ↔ a < b := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumRelationExact.lexRightIff certificate a b
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_0cb861f852ad
#print axioms Peanlib.FinFunctionExact.exact_5f944648ab28
#print axioms Peanlib.FinFunctionExact.exact_456c6992a118
#print axioms Peanlib.FinFunctionExact.exact_3c66279c1a78
#print axioms Peanlib.FinFunctionExact.exact_e1f10a2268dd
#print axioms Peanlib.FinFunctionExact.exact_a3efdb040585
#print axioms Peanlib.FinFunctionExact.exact_20c889b853a8
#print axioms Peanlib.FinFunctionExact.exact_7c264170b50a
#print axioms Peanlib.FinFunctionExact.exact_503dc6b642de
#print axioms Peanlib.FinFunctionExact.exact_ef63cba42d8d
