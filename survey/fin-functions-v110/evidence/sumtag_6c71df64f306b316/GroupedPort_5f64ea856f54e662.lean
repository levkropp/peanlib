import Replay
import FinTableBase
import FinTableSupport
import SumBasicExact
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Sum.Order
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9ea335131832 : type_of% @not_isLeft_and_isRight := by
  intro α β x
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.notBoth certificate x

theorem exact_5d93141eba0c : type_of% @Sum.eq_left_iff_getLeft_eq := by
  intro α β x a
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.eqLeft certificate x a

theorem exact_4007f6a7b3a6 : type_of% @Sum.eq_right_iff_getRight_eq := by
  intro α β x b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.eqRight certificate x b

theorem exact_f85535b46c0c : type_of% @Sum.getLeft_eq_getLeft? := by
  intro α β x h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.getLeftEq certificate x h1 h2

theorem exact_3b37ab4e1644 : type_of% @Sum.getRight_eq_getRight? := by
  intro α β x h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.getRightEq certificate x h1 h2

theorem exact_6643f863149a : type_of% @Sum.isSome_getLeft?_iff_isLeft := by
  intro α β x
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.someLeftIff certificate x

theorem exact_6362e7317cf3 : type_of% @Sum.isSome_getRight?_iff_isRight := by
  intro α β x
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.someRightIff certificate x

theorem exact_80bc40f2b12a : type_of% @Sum.update_inl_apply_inr := by
  intro α β γ inst f i j x
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.updateCrossLR certificate f i j x

theorem exact_b25ab01b72a7 : type_of% @Sum.update_inr_apply_inl := by
  intro α β γ inst f i j x
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.updateCrossRL certificate f i j x

theorem exact_06a3b60a582e : type_of% @Sum.swap_leftInverse := by
  intro α β x
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.swapInv certificate x

theorem exact_26e5a3816072 : type_of% @Sum.swap_rightInverse := by
  intro α β x
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.swapInv certificate x

theorem exact_291a44b9033d : type_of% @Sum.LiftRel.isLeft_congr := by
  intro α β γ δ r s x y h
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.liftLeftCongr certificate h

theorem exact_216f1b65387f : type_of% @Sum.LiftRel.isRight_congr := by
  intro α β γ δ r s x y h
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.liftRightCongr certificate h

theorem exact_76f8e4dd2479 : type_of% @Sum.LiftRel.isLeft_left := by
  intro α β γ δ r s x c h
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.liftLeftL certificate h

theorem exact_ae21621c95ff : type_of% @Sum.LiftRel.isLeft_right := by
  intro α β γ δ r s y a h
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.liftLeftR certificate h

theorem exact_4fc4869c6903 : type_of% @Sum.LiftRel.isRight_left := by
  intro α β γ δ r s x d h
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.liftRightL certificate h

theorem exact_42c48d48da85 : type_of% @Sum.LiftRel.isRight_right := by
  intro α β γ δ r s y b h
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.liftRightR certificate h

theorem exact_b6b8905c7952 : type_of% @Sum.LiftRel.exists_of_isLeft_left := by
  intro α β γ δ r s x y h hx
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.existsLeftL certificate h hx

theorem exact_6ae0b0015412 : type_of% @Sum.LiftRel.exists_of_isLeft_right := by
  intro α β γ δ r s x y h hy
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.existsLeftR certificate h hy

theorem exact_9943f02978e2 : type_of% @Sum.LiftRel.exists_of_isRight_left := by
  intro α β γ δ r s x y h hx
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.existsRightL certificate h hx

theorem exact_8e6e78c385c5 : type_of% @Sum.LiftRel.exists_of_isRight_right := by
  intro α β γ δ r s x y h hy
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.existsRightR certificate h hy

theorem exact_3dcc1de7be07 : type_of% @Sum.not_inl_le_inr := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.ordinaryNotLeLR certificate b a

theorem exact_647872b732f3 : type_of% @Sum.not_inl_lt_inr := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.ordinaryNotLtLR certificate b a

theorem exact_7db77dcae578 : type_of% @Sum.not_inr_le_inl := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.ordinaryNotLeRL certificate a b

theorem exact_0157652702a9 : type_of% @Sum.not_inr_lt_inl := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.ordinaryNotLtRL certificate a b

theorem exact_ef52a788b3ca : type_of% @Sum.swap_le_swap_iff := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.swapLe certificate a b

theorem exact_2b754bf0b1e9 : type_of% @Sum.swap_lt_swap_iff := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.swapLt certificate a b

theorem exact_94433439b934 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (a:α) (b:β), Sum.Lex (·≤·) (·≤·) (.inl a:α⊕β) (.inr b) := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.lexLeLR certificate a b

theorem exact_a1f99303ed3d : ∀ {α:Type u} {β:Type v} [LT α] [LT β] (a:α) (b:β), Sum.Lex (·<·) (·<·) (.inl a:α⊕β) (.inr b) := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.lexLtLR certificate a b

theorem exact_42ef29c87fbf : ∀ {α:Type u} {β:Type v} [LE α] [LE β] {a:α} {b:β}, ¬Sum.Lex (·≤·) (·≤·) (.inr b:α⊕β) (.inl a) := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.lexNotLeRL certificate a b

theorem exact_a2125ee675cd : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {a:α} {b:β}, ¬Sum.Lex (·<·) (·<·) (.inr b:α⊕β) (.inl a) := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact Peanlib.SumBasicExact.lexNotLtRL certificate a b
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9ea335131832
#print axioms Peanlib.FinFunctionExact.exact_5d93141eba0c
#print axioms Peanlib.FinFunctionExact.exact_4007f6a7b3a6
#print axioms Peanlib.FinFunctionExact.exact_f85535b46c0c
#print axioms Peanlib.FinFunctionExact.exact_3b37ab4e1644
#print axioms Peanlib.FinFunctionExact.exact_6643f863149a
#print axioms Peanlib.FinFunctionExact.exact_6362e7317cf3
#print axioms Peanlib.FinFunctionExact.exact_80bc40f2b12a
#print axioms Peanlib.FinFunctionExact.exact_b25ab01b72a7
#print axioms Peanlib.FinFunctionExact.exact_06a3b60a582e
#print axioms Peanlib.FinFunctionExact.exact_26e5a3816072
#print axioms Peanlib.FinFunctionExact.exact_291a44b9033d
#print axioms Peanlib.FinFunctionExact.exact_216f1b65387f
#print axioms Peanlib.FinFunctionExact.exact_76f8e4dd2479
#print axioms Peanlib.FinFunctionExact.exact_ae21621c95ff
#print axioms Peanlib.FinFunctionExact.exact_4fc4869c6903
#print axioms Peanlib.FinFunctionExact.exact_42c48d48da85
#print axioms Peanlib.FinFunctionExact.exact_b6b8905c7952
#print axioms Peanlib.FinFunctionExact.exact_6ae0b0015412
#print axioms Peanlib.FinFunctionExact.exact_9943f02978e2
#print axioms Peanlib.FinFunctionExact.exact_8e6e78c385c5
#print axioms Peanlib.FinFunctionExact.exact_3dcc1de7be07
#print axioms Peanlib.FinFunctionExact.exact_647872b732f3
#print axioms Peanlib.FinFunctionExact.exact_7db77dcae578
#print axioms Peanlib.FinFunctionExact.exact_0157652702a9
#print axioms Peanlib.FinFunctionExact.exact_ef52a788b3ca
#print axioms Peanlib.FinFunctionExact.exact_2b754bf0b1e9
#print axioms Peanlib.FinFunctionExact.exact_94433439b934
#print axioms Peanlib.FinFunctionExact.exact_a1f99303ed3d
#print axioms Peanlib.FinFunctionExact.exact_42ef29c87fbf
#print axioms Peanlib.FinFunctionExact.exact_a2125ee675cd
